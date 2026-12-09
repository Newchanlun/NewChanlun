//! #1394 C：S3 的内容节点持久边界，使用调用方的同一个 SQLite 事务。
//!
//! s-content/1 与旧 evidence-graph 码本分表；只有新 s-session/3 域可以初始化或读取。
//! 本层保存节点，不发布 cut、不核业务出生许可；完整闭包和独立索引仍由发布者核验。

use crate::v3::audit_store::{CodecRead, NativeAdmission};
use newchan_rust::s_content::{
    self, code, CodecError, NodeDigest, NodeRead, NodeSink, NodeSource, NodeStore,
};
use rusqlite::{params, Connection, OptionalExtension, Transaction};
use s_content::capture_allocation::scratch::{NativeReservation, WorkScope};
use std::collections::BTreeMap;

fn storage_error(error: impl std::fmt::Display) -> CodecError {
    CodecError::new(code::SOURCE, format!("S3 内容存储：{error}"))
}

/// 实际 SELECT 自有 guard 在文本转换内部先核 NOMEM，再开放借用。
fn query_text_equals(
    conn: &Connection,
    sql: &std::ffi::CStr,
    column_name: &'static str,
    expected: &str,
) -> rusqlite::Result<Option<bool>> {
    let mut stmt = newchan_rust::sqlite_checked::CheckedStatement::prepare(conn, sql)?;
    let result = match stmt.next()? {
        Some(mut row) => Some(
            row.text(0).map_err(|cause| match cause {
                rusqlite::Error::InvalidColumnType(index, _, kind) => {
                    rusqlite::Error::InvalidColumnType(index, column_name.to_owned(), kind)
                }
                cause => cause,
            })? == expected,
        ),
        None => None,
    };
    stmt.finalize()?;
    Ok(result)
}

fn ensure_domain(conn: &Connection) -> Result<(), CodecError> {
    let protocol = query_text_equals(
        conn,
        c"SELECT protocol_revision FROM s_protocol_meta WHERE singleton=1",
        "protocol_revision",
        "s-session/3",
    )
    .map_err(storage_error)?;
    if protocol != Some(true) {
        return Err(CodecError::new(
            code::FORMAT,
            "内容节点表只属于已登记的 s-session/3 域",
        ));
    }
    Ok(())
}

pub(super) fn ensure_format(conn: &Connection) -> Result<(), CodecError> {
    ensure_domain(conn)?;
    let format = query_text_equals(
        conn,
        c"SELECT content_format FROM s_content_meta WHERE singleton=1",
        "content_format",
        s_content::CONTENT_FORMAT,
    )
    .map_err(storage_error)?;
    if format != Some(true) {
        return Err(CodecError::new(
            code::FORMAT,
            "内容存储缺少 s-content/1 格式登记",
        ));
    }
    Ok(())
}

pub(super) const SCHEMA: &str = "CREATE TABLE IF NOT EXISTS s_content_meta (
        singleton INTEGER PRIMARY KEY CHECK(singleton=1), content_format TEXT NOT NULL
    );
    CREATE TABLE IF NOT EXISTS s_content_nodes (
        digest BLOB PRIMARY KEY CHECK(typeof(digest)='blob' AND length(digest)=32),
        tag INTEGER NOT NULL CHECK(tag>=0 AND tag<=255), body BLOB NOT NULL
    ) WITHOUT ROWID;";

/// 仅在调用者的新 S3 域事务内初始化；不会升级旧域或改写既存格式登记。
pub(super) fn init_schema(tx: &Transaction<'_>) -> Result<(), CodecError> {
    ensure_domain(tx)?;
    tx.execute_batch(SCHEMA).map_err(storage_error)?;
    tx.execute(
        "INSERT OR IGNORE INTO s_content_meta VALUES(1, ?1)",
        params![s_content::CONTENT_FORMAT],
    )
    .map_err(storage_error)?;
    ensure_format(tx)
}

fn check_digest(digest: &NodeDigest, tag: u8, body: &[u8]) -> Result<(), CodecError> {
    if s_content::frame(tag, body) != *digest {
        return Err(CodecError::new(
            code::NODE_DIGEST,
            format!("{} 的节点原件与摘要不符", s_content::root_string(digest)),
        ));
    }
    Ok(())
}

fn read_node(conn: &Connection, digest: &NodeDigest) -> Result<NodeRead, CodecError> {
    match read_checked_node(conn, digest)? {
        None => Ok(NodeRead::Missing),
        Some(frame) => {
            let (tag, body) = frame.into_parts();
            Ok(NodeRead::Found { tag, body })
        }
    }
}

fn read_material(
    conn: &Connection,
    digest: &NodeDigest,
) -> Result<Option<(u8, Vec<u8>)>, CodecError> {
    Ok(
        read_material_reserved(conn, digest, None)?.map(|(tag, body, permit)| {
            debug_assert!(permit.is_none());
            (tag, body)
        }),
    )
}
/// 无 scope 节点读的缓存语句文本；#1890 只读快照的第 4 道门按它找同文语句。
pub(crate) const READ_NODE_SQL: &str = "SELECT tag, body FROM s_content_nodes WHERE digest=?1";
const READ_NODE_SQL_C: &std::ffi::CStr = c"SELECT tag, body FROM s_content_nodes WHERE digest=?1";
const MAIN_NODES_SCHEMA_SENTINEL_C: &std::ffi::CStr = c"SELECT 0 FROM main.s_content_nodes WHERE 0";

/// O(1) 纯 FFI 查询当前连接是否启用 `SQLITE_DBCONFIG_DEFENSIVE`。
/// 开启后 SQLite 禁止通过 `PRAGMA main.schema_version = N` 写回旧 schema cookie（写入退化为 no-op），
/// 保证 `DROP + CREATE` 替换来源后 `OwnedMainSchemaSentinel` 必因 cookie 推进触发重编译。
#[inline]
pub(crate) fn sqlite_defensive_enabled(db: *mut rusqlite::ffi::sqlite3) -> bool {
    let mut enabled: std::ffi::c_int = 0;
    // SAFETY：op = -1 仅只读查询 SQLITE_DBCONFIG_DEFENSIVE，不修改连接配置。
    let rc = unsafe {
        rusqlite::ffi::sqlite3_db_config(
            db,
            rusqlite::ffi::SQLITE_DBCONFIG_DEFENSIVE,
            -1 as std::ffi::c_int,
            &mut enabled as *mut std::ffi::c_int,
        )
    };
    rc == rusqlite::ffi::SQLITE_OK && enabled != 0
}

/// 私有 RAII 无行 `main` schema 见证语句，仅在 `clean_immediate = Some(_)` 时随快照缓存持有。
/// SQLite 的 `OP_SetCookie` 仅对 `temp` 立即置位 `sqlite3_expired`，同事务 `main` DDL
/// （如 `ALTER TABLE main.… RENAME` 后建同名视图/表，或 `DROP TABLE main.…`）只在
/// `sqlite3_step` 执行 `OP_Transaction` 核对 `main` schema cookie 与 `iGeneration` 时触发重编译。
/// `WHERE 0` 仅走 `Init -> Transaction -> Goto -> Halt`，不扫表、不产行、稳态不调用授权器。
pub(crate) struct OwnedMainSchemaSentinel {
    raw: std::ptr::NonNull<rusqlite::ffi::sqlite3_stmt>,
}

impl OwnedMainSchemaSentinel {
    pub(crate) fn prepare(conn: &Connection, sql: &std::ffi::CStr) -> Option<Self> {
        use rusqlite::ffi;
        let db = unsafe { conn.handle() };
        let mut raw: *mut ffi::sqlite3_stmt = std::ptr::null_mut();
        let rc = unsafe {
            ffi::sqlite3_prepare_v2(
                db,
                sql.as_ptr(),
                sql.to_bytes_with_nul().len() as std::ffi::c_int,
                &mut raw,
                std::ptr::null_mut(),
            )
        };
        if rc != ffi::SQLITE_OK {
            if !raw.is_null() {
                unsafe {
                    ffi::sqlite3_finalize(raw);
                }
            }
            return None;
        }
        std::ptr::NonNull::new(raw).map(|raw| Self { raw })
    }

    #[inline]
    pub(crate) fn is_unchanged(&self) -> bool {
        use rusqlite::ffi;
        let raw = self.raw.as_ptr();
        // SAFETY：语句由 self 持有，尚未 finalize；先查 sqlite3_expired 避免在已过期或更换授权器后触发重编译。
        if unsafe { ffi::sqlite3_expired(raw) } != 0 {
            return false;
        }
        let step_rc = unsafe { ffi::sqlite3_step(raw) };
        let reprepares =
            unsafe { ffi::sqlite3_stmt_status(raw, ffi::SQLITE_STMTSTATUS_REPREPARE, 0) };
        let reset_rc = unsafe { ffi::sqlite3_reset(raw) };
        step_rc == ffi::SQLITE_DONE
            && reset_rc == ffi::SQLITE_OK
            && reprepares == 0
            && unsafe { ffi::sqlite3_expired(raw) } == 0
    }
}

impl Drop for OwnedMainSchemaSentinel {
    fn drop(&mut self) {
        // SAFETY：OwnedMainSchemaSentinel 仅存于借用 Transaction 的结构体中，析构必先于连接关闭。
        unsafe {
            rusqlite::ffi::sqlite3_finalize(self.raw.as_ptr());
        }
    }
}

/// 私有 RAII 预编译 `READ_NODE_SQL` 语句，仅存于借用 `&Transaction` 的
/// `SnapshotFrames` 与 `TxStore` 内，确保析构必先于连接关闭。
/// 1) `sqlite3_expired(raw)` 以 O(1) 替代逐条遍历 `sqlite3_next_stmt`（DDL/authorizer 会令本连接全部语句过期）；
/// 2) 真实 SQL 读取直接复用已编译语句，省去 `rusqlite::StatementCache` 的 LRU 散列与出入表开销。
struct OwnedReadStmt {
    raw: std::ptr::NonNull<rusqlite::ffi::sqlite3_stmt>,
    db_handle: usize,
}

impl Drop for OwnedReadStmt {
    fn drop(&mut self) {
        // SAFETY：OwnedReadStmt 仅存于借用 Transaction 的结构体中，析构时连接与句柄仍存活。
        unsafe {
            rusqlite::ffi::sqlite3_finalize(self.raw.as_ptr());
        }
    }
}

struct StmtResetGuard(*mut rusqlite::ffi::sqlite3_stmt);
impl Drop for StmtResetGuard {
    fn drop(&mut self) {
        // SAFETY：无论正常返回、错误还是 panic，均立刻复位语句并清空绑定（含 SQLITE_STATIC 指针）。
        unsafe {
            rusqlite::ffi::sqlite3_reset(self.0);
            rusqlite::ffi::sqlite3_clear_bindings(self.0);
        }
    }
}

fn sqlite_last_error(db: *mut rusqlite::ffi::sqlite3, rc: std::ffi::c_int) -> rusqlite::Error {
    // SAFETY：仅只读获取当前连接最近错误码与错误文本。
    let ext = unsafe { rusqlite::ffi::sqlite3_extended_errcode(db) };
    let msg = unsafe {
        let p = rusqlite::ffi::sqlite3_errmsg(db);
        if p.is_null() {
            None
        } else {
            Some(std::ffi::CStr::from_ptr(p).to_string_lossy().into_owned())
        }
    };
    let code = if ext != 0 { ext } else { rc };
    rusqlite::Error::SqliteFailure(rusqlite::ffi::Error::new(code), msg)
}

fn check_sqlite_nomem(db: *mut rusqlite::ffi::sqlite3) -> Result<(), CodecError> {
    // SAFETY：仅查询当前连接的只读错误码以捕捉 SQLITE_NOMEM，不改连接状态。
    let code = unsafe { rusqlite::ffi::sqlite3_errcode(db) };
    if code & 255 == rusqlite::ffi::SQLITE_NOMEM {
        return Err(storage_error(rusqlite::Error::SqliteFailure(
            rusqlite::ffi::Error::new(code),
            None,
        )));
    }
    Ok(())
}

fn sqlite_data_type(col_type: std::ffi::c_int) -> rusqlite::types::Type {
    use rusqlite::ffi;
    match col_type {
        ffi::SQLITE_INTEGER => rusqlite::types::Type::Integer,
        ffi::SQLITE_FLOAT => rusqlite::types::Type::Real,
        ffi::SQLITE_TEXT => rusqlite::types::Type::Text,
        ffi::SQLITE_BLOB => rusqlite::types::Type::Blob,
        _ => rusqlite::types::Type::Null,
    }
}

impl OwnedReadStmt {
    fn prepare(conn: &Connection) -> Result<Self, CodecError> {
        use rusqlite::ffi;
        let db = unsafe { conn.handle() };
        let mut raw: *mut ffi::sqlite3_stmt = std::ptr::null_mut();
        let rc = unsafe {
            ffi::sqlite3_prepare_v2(
                db,
                READ_NODE_SQL_C.as_ptr(),
                READ_NODE_SQL_C.to_bytes_with_nul().len() as std::ffi::c_int,
                &mut raw,
                std::ptr::null_mut(),
            )
        };
        if rc != ffi::SQLITE_OK {
            if !raw.is_null() {
                unsafe {
                    ffi::sqlite3_finalize(raw);
                }
            }
            return Err(storage_error(sqlite_last_error(db, rc)));
        }
        let raw = std::ptr::NonNull::new(raw)
            .ok_or_else(|| storage_error("预编译 READ_NODE_SQL 返回空句柄"))?;
        Ok(Self {
            raw,
            db_handle: db as usize,
        })
    }

    #[inline]
    fn is_expired(&self) -> bool {
        // SAFETY：语句由 self 持有，尚未 finalize。
        unsafe { rusqlite::ffi::sqlite3_expired(self.raw.as_ptr()) != 0 }
    }

    fn query_row_raw_uncounted<R>(
        &mut self,
        conn: &Connection,
        digest: &NodeDigest,
        on_row: impl FnOnce(i64, &[u8]) -> Result<R, CodecError>,
    ) -> Result<Option<R>, CodecError> {
        use rusqlite::ffi;
        let db = unsafe { conn.handle() };
        debug_assert_eq!(self.db_handle, db as usize);
        let stmt = self.raw.as_ptr();
        let _guard = StmtResetGuard(stmt);
        let bind_rc = unsafe {
            ffi::sqlite3_bind_blob(
                stmt,
                1,
                digest.as_ptr().cast(),
                digest.len() as std::ffi::c_int,
                ffi::SQLITE_STATIC(),
            )
        };
        if bind_rc != ffi::SQLITE_OK {
            return Err(storage_error(sqlite_last_error(db, bind_rc)));
        }
        let step_rc = unsafe { ffi::sqlite3_step(stmt) };
        if step_rc == ffi::SQLITE_DONE {
            return Ok(None);
        }
        if step_rc != ffi::SQLITE_ROW {
            return Err(storage_error(sqlite_last_error(db, step_rc)));
        }
        let tag_type = unsafe { ffi::sqlite3_column_type(stmt, 0) };
        if tag_type != ffi::SQLITE_INTEGER {
            check_sqlite_nomem(db)?;
            return Err(storage_error(rusqlite::Error::InvalidColumnType(
                0,
                String::new(),
                sqlite_data_type(tag_type),
            )));
        }
        let tag_i64 = unsafe { ffi::sqlite3_column_int64(stmt, 0) };
        let body_type = unsafe { ffi::sqlite3_column_type(stmt, 1) };
        if body_type != ffi::SQLITE_BLOB {
            check_sqlite_nomem(db)?;
            return Err(storage_error(rusqlite::Error::InvalidColumnType(
                1,
                String::new(),
                sqlite_data_type(body_type),
            )));
        }
        let ptr = unsafe { ffi::sqlite3_column_blob(stmt, 1) };
        let len = unsafe { ffi::sqlite3_column_bytes(stmt, 1) };
        check_sqlite_nomem(db)?;
        let bytes: &[u8] = if len == 0 {
            &[]
        } else if len > 0 && !ptr.is_null() {
            // SAFETY：行仍停在 SQLITE_ROW，_guard 析构前不会 reset/finalize；len > 0 且非空。
            unsafe { std::slice::from_raw_parts(ptr.cast::<u8>(), len as usize) }
        } else {
            return Err(storage_error("SQLite 返回非法 BLOB 长度或空指针"));
        };
        on_row(tag_i64, bytes).map(Some)
    }

    fn query_row_uncounted<R>(
        &mut self,
        conn: &Connection,
        digest: &NodeDigest,
        on_row: impl FnOnce(u8, &[u8]) -> Result<R, CodecError>,
    ) -> Result<Option<R>, CodecError> {
        self.query_row_raw_uncounted(conn, digest, |tag_i64, bytes| {
            let tag = u8::try_from(tag_i64)
                .map_err(|_| CodecError::new(code::NODE_DIGEST, "节点 tag 超过一个字节"))?;
            #[cfg(all(test, feature = "s_incremental"))]
            RUNTIME_READS.with(|reads| {
                if let Some(reads) = reads.borrow_mut().as_mut() {
                    reads.insert(*digest);
                }
            });
            on_row(tag, bytes)
        })
    }

    fn query_raw_or_reprepare<R>(
        slot: &mut Option<Self>,
        conn: &Connection,
        digest: &NodeDigest,
        on_row: impl FnOnce(i64, &[u8]) -> Result<R, CodecError>,
    ) -> Result<Option<R>, CodecError> {
        #[cfg(test)]
        SQL_READS.with(|calls| calls.set(calls.get() + 1));
        if slot.as_ref().is_some_and(Self::is_expired) {
            *slot = None;
        }
        if slot.is_none() {
            *slot = Some(Self::prepare(conn)?);
        }
        let res = slot
            .as_mut()
            .unwrap()
            .query_row_raw_uncounted(conn, digest, on_row);
        if let Err(ref e) = res {
            if e.code() == code::SOURCE {
                *slot = None;
            }
        }
        res
    }

    fn query_or_reprepare<R>(
        slot: &mut Option<Self>,
        conn: &Connection,
        digest: &NodeDigest,
        on_row: impl FnOnce(u8, &[u8]) -> Result<R, CodecError>,
    ) -> Result<Option<R>, CodecError> {
        Self::query_raw_or_reprepare(slot, conn, digest, |tag_i64, bytes| {
            let tag = u8::try_from(tag_i64)
                .map_err(|_| CodecError::new(code::NODE_DIGEST, "节点 tag 超过一个字节"))?;
            #[cfg(all(test, feature = "s_incremental"))]
            RUNTIME_READS.with(|reads| {
                if let Some(reads) = reads.borrow_mut().as_mut() {
                    reads.insert(*digest);
                }
            });
            on_row(tag, bytes)
        })
    }
}
fn read_material_reserved(
    conn: &Connection,
    digest: &NodeDigest,
    work: Option<&WorkScope>,
) -> Result<Option<(u8, Vec<u8>, Option<NativeReservation>)>, CodecError> {
    #[cfg(test)]
    SQL_READS.with(|calls| calls.set(calls.get() + 1));
    // 保留无 scope 路线原有的 statement cache；两路只改变正文取得/许可方式。
    let result: Option<(i64, Vec<u8>, Option<NativeReservation>)> = if work.is_none() {
        conn.prepare_cached(READ_NODE_SQL)
            .map_err(storage_error)?
            .query_row(params![&digest[..]], |row| {
                Ok((row.get(0)?, row.get(1)?, None))
            })
            .optional()
            .map_err(storage_error)?
    } else {
        let mut stmt = conn.prepare_cached(READ_NODE_SQL).map_err(storage_error)?;
        let mut rows = stmt.query(params![&digest[..]]).map_err(storage_error)?;
        match rows.next().map_err(storage_error)? {
            Some(row) => {
                let check_nomem = || -> Result<(), CodecError> {
                    // SAFETY：仅查询当前连接的只读错误码以捕捉 SQLITE_NOMEM，不改连接状态。
                    let code = unsafe { rusqlite::ffi::sqlite3_errcode(conn.handle()) };
                    if code & 255 == rusqlite::ffi::SQLITE_NOMEM {
                        return Err(storage_error(rusqlite::Error::SqliteFailure(
                            rusqlite::ffi::Error::new(code),
                            None,
                        )));
                    }
                    Ok(())
                };
                let tag = match row.get_ref(0).map_err(storage_error)? {
                    rusqlite::types::ValueRef::Integer(v) => v,
                    other => {
                        check_nomem()?;
                        return Err(storage_error(rusqlite::Error::InvalidColumnType(
                            0,
                            String::new(),
                            other.data_type(),
                        )));
                    }
                };
                let bytes = match row.get_ref(1).map_err(storage_error)? {
                    rusqlite::types::ValueRef::Blob(b) => b,
                    other => {
                        check_nomem()?;
                        return Err(storage_error(rusqlite::Error::InvalidColumnType(
                            1,
                            String::new(),
                            other.data_type(),
                        )));
                    }
                };
                check_nomem()?;
                let (body, permit) = native_body_reserved(work, bytes)?;
                Some((tag, body, permit))
            }
            None => None,
        }
    };
    let Some(row) = result else {
        return Ok(None);
    };
    // 失败前保持聚合所有权：body 字段先析构，permit 字段随后归还。
    let tag = u8::try_from(row.0)
        .map_err(|_| CodecError::new(code::NODE_DIGEST, "节点 tag 超过一个字节"))?;
    let (_, body, permit) = row;
    #[cfg(all(test, feature = "s_incremental"))]
    RUNTIME_READS.with(|reads| {
        if let Some(reads) = reads.borrow_mut().as_mut() {
            reads.insert(*digest);
        }
    });
    Ok(Some((tag, body, permit)))
}

pub(super) fn native_body_reserved(
    work: Option<&WorkScope>,
    body: &[u8],
) -> Result<(Vec<u8>, Option<NativeReservation>), CodecError> {
    let permit = work.map(|w| w.reserve_native(body.len())).transpose()?;
    let mut result = Vec::new();
    result.try_reserve_exact(body.len()).map_err(|_| {
        work.map_or_else(
            || CodecError::new(s_content::capture_allocation::LIMIT, "Native正文分配失败"),
            |w| w.reject(s_content::capture_allocation::scratch::ScratchFailure::Allocation),
        )
    })?;
    result.extend_from_slice(body);
    Ok((result, permit))
}
/// 新整树上界先许可，旧许可仍持有；插入完成后用新许可承接现有树。
/// 避免把每次可能 split 的最坏路径当成永久新增节点，累计成 n log n 的虚费。
pub(super) fn native_tree_storage<K, V>(
    work: Option<&WorkScope>,
    len: usize,
) -> Result<Option<NativeReservation>, CodecError> {
    let Some(work) = work else {
        return Ok(None);
    };
    #[cfg(feature = "s_incremental")]
    {
        work.reserve_native(crate::v3::audit_retention::tree_slots::<K, V>(len))
            .map(Some)
    }
    #[cfg(not(feature = "s_incremental"))]
    {
        let _ = len;
        Err(work.reject(s_content::capture_allocation::scratch::ScratchFailure::Ledger))
    }
}

fn read_checked_node_scoped(
    conn: &Connection,
    digest: &NodeDigest,
    work: Option<&WorkScope>,
) -> Result<Option<s_content::job::ScopedFrame>, CodecError> {
    match read_material_reserved(conn, digest, work)? {
        None => Ok(None),
        Some((tag, body, permit)) => {
            let frame = s_content::job::CheckedFrame::checked(digest, tag, body)?;
            Ok(Some(s_content::job::ScopedFrame::new(frame, permit)))
        }
    }
}

#[cfg(test)]
thread_local! { static SQL_READS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) }; }

#[cfg(test)]
pub(super) fn sql_reads_on_thread() -> u64 {
    SQL_READS.with(std::cell::Cell::get)
}

#[cfg(all(test, feature = "s_incremental"))]
thread_local! { static RUNTIME_READS: std::cell::RefCell<Option<std::collections::BTreeSet<NodeDigest>>> = const { std::cell::RefCell::new(None) }; }
#[cfg(all(test, feature = "s_incremental"))]
pub(super) fn begin_runtime_reads() {
    RUNTIME_READS.with(|reads| {
        assert!(reads.borrow().is_none());
        *reads.borrow_mut() = Some(Default::default());
    });
}
#[cfg(all(test, feature = "s_incremental"))]
pub(super) fn end_runtime_reads() -> Vec<NodeDigest> {
    RUNTIME_READS.with(|reads| reads.borrow_mut().take().unwrap().into_iter().collect())
}

fn read_checked_node(
    conn: &Connection,
    digest: &NodeDigest,
) -> Result<Option<s_content::job::CheckedFrame>, CodecError> {
    match read_material(conn, digest)? {
        None => Ok(None),
        Some((tag, body)) => s_content::job::CheckedFrame::checked(digest, tag, body).map(Some),
    }
}

// 仅限制优化资格；不是请求预算，也不是全部 heap/RSS 上界。
const SAME_MATERIAL_BYTES: usize = 4 * 1024 * 1024;
const SAME_MATERIAL_ENTRIES: usize = 65_536;
#[derive(Default)]
struct SameMaterial {
    frames: BTreeMap<
        NodeDigest,
        (
            s_content::capture_allocation::native_owned::NativeValue<s_content::job::CheckedFrame>,
            usize,
        ),
    >,
    retained_capacity: usize,
    // frames 先析构；许可只在整棵实际树释放后归还。
    tree_permit: Option<NativeReservation>,
}

impl SameMaterial {
    fn check(
        &mut self,
        digest: &NodeDigest,
        tag: u8,
        body: Vec<u8>,
    ) -> Result<s_content::job::CheckedFrame, CodecError> {
        self.check_with_limits(
            digest,
            tag,
            body,
            SAME_MATERIAL_BYTES,
            SAME_MATERIAL_ENTRIES,
        )
    }

    fn check_with_limits(
        &mut self,
        digest: &NodeDigest,
        tag: u8,
        body: Vec<u8>,
        max_bytes: usize,
        max_entries: usize,
    ) -> Result<s_content::job::CheckedFrame, CodecError> {
        self.check_with_limits_admitted(digest, tag, body, max_bytes, max_entries, None)
    }
    fn check_with_limits_admitted(
        &mut self,
        digest: &NodeDigest,
        tag: u8,
        body: Vec<u8>,
        max_bytes: usize,
        max_entries: usize,
        work: Option<&WorkScope>,
    ) -> Result<s_content::job::CheckedFrame, CodecError> {
        let body = if let Some((old, _)) = self.frames.get(digest) {
            match old.try_rebind_same_material(digest, tag, body) {
                s_content::job::SameMaterialRebind::Same(frame) => return Ok(frame),
                s_content::job::SameMaterialRebind::Changed(body) => {
                    let (_, capacity) = self.frames.remove(digest).expect("已找到的局部素材");
                    self.retained_capacity -= capacity;
                    body
                }
            }
        } else {
            body
        };
        let frame = s_content::job::CheckedFrame::checked(digest, tag, body)?;
        // 复制前先按长度/条数筛选，复制后再按 Vec 的实际 capacity 筛选。
        let remaining = max_bytes.saturating_sub(self.retained_capacity);
        if self.frames.len() < max_entries && frame.body().len() <= remaining {
            let next = self
                .frames
                .len()
                .checked_add(1)
                .ok_or_else(|| NativeAdmission(work).native_overflow())?;
            let tree_permit = native_tree_storage::<
                NodeDigest,
                (s_content::job::CheckedFrame, usize),
            >(work, next)?;
            let (retained, body_permit) = native_body_reserved(work, frame.body())?;
            let capacity = retained.capacity();
            if capacity <= remaining {
                let proof = frame.checked_same_material(digest, tag, retained)?;
                let proof = match body_permit {
                    Some(permit) => permit.hold(proof),
                    None => s_content::capture_allocation::native_owned::NativeValue::without_reservation(proof),
                };
                self.frames.insert(*digest, (proof, capacity));
                self.tree_permit = tree_permit;
                self.retained_capacity += capacity;
            }
        }
        Ok(frame)
    }
}

/// 直接 PRAGMA 的 metadata 也属于证据：SQLITE_IGNORE 可成功返回零列，必须拒绝。
/// 所有行严格取型并读到末尾；正常空列表仅在列名/列数已核实后才成立。
fn native_pragma_rows<T>(
    conn: &Connection,
    sql: &str,
    columns: &[&str],
    mut decode: impl FnMut(&rusqlite::Row<'_>) -> rusqlite::Result<T>,
) -> Result<Vec<T>, CodecError> {
    let mut stmt = conn.prepare(sql).map_err(storage_error)?;
    let result = (|| {
        if stmt.column_names() != columns {
            return Err(storage_error(format!("Native PRAGMA metadata 不符：{sql}")));
        }
        let mut rows = stmt.query([]).map_err(storage_error)?;
        let mut values = Vec::new();
        while let Some(row) = rows.next().map_err(storage_error)? {
            values.push(decode(row).map_err(storage_error)?);
        }
        Ok(values)
    })();
    let finalized = stmt.finalize().map_err(storage_error);
    let values = result?;
    finalized?;
    Ok(values)
}

/// #1488 owner effects 复用同一节点保持判据，不另造宽严两档。
#[cfg(feature = "s_incremental")]
pub(crate) fn owner_node_insert_gate(tx: &Transaction<'_>) -> Result<bool, CodecError> {
    native_insert_can_preserve(tx)
}

/// 核验 `required` 全部是 `main` 真实普通表（非 view / virtual）且未被任何 `temp` 同名表或视图遮蔽；
/// 沿用 `native_pragma_rows` 列名与 `sqlite_temp_schema` 见证，authorizer 忽略 PRAGMA 时自动拒装。
fn is_plain_create_table_sql(sql: Option<&str>) -> bool {
    sql.is_some_and(|s| {
        let mut words = s.split_whitespace();
        words
            .next()
            .is_some_and(|w| w.eq_ignore_ascii_case("CREATE"))
            && words
                .next()
                .is_some_and(|w| w.eq_ignore_ascii_case("TABLE"))
    })
}

fn main_tables_present_in_master(conn: &Connection, required: &[&str]) -> bool {
    let Ok(mut stmt) = newchan_rust::sqlite_checked::CheckedStatement::prepare(
        conn,
        c"SELECT name, type, sql FROM main.sqlite_master",
    ) else {
        return false;
    };
    let mut matched = vec![0u8; required.len()];
    let mut has_non_plain_table = false;
    loop {
        match stmt.next() {
            Ok(Some(mut row)) => {
                let is_table = match row.text(1) {
                    Ok(kind) => kind == "table",
                    Err(_) => return false,
                };
                let plain_table = match row.optional_text(2) {
                    Ok(sql) => is_table && is_plain_create_table_sql(sql),
                    Err(_) => return false,
                };
                // 若 main 中存在任何非普通 CREATE TABLE 的表项（如 VIRTUAL TABLE），无法仅靠
                // sqlite_master 区分其 shadow 表，保守拒绝。
                if is_table && !plain_table {
                    has_non_plain_table = true;
                }
                let Ok(name) = row.text(0) else {
                    return false;
                };
                for (slot, req) in matched.iter_mut().zip(required.iter()) {
                    if name.eq_ignore_ascii_case(req) {
                        *slot = if plain_table && *slot == 0 { 1 } else { 2 };
                    }
                }
            }
            Ok(None) => break,
            Err(_) => return false,
        }
    }
    if stmt.finalize().is_err() || has_non_plain_table {
        return false;
    }
    matched.into_iter().all(|count| count == 1)
}

pub(crate) fn main_tables_unshadowed(conn: &Connection, required: &[&str]) -> bool {
    let db = unsafe { conn.handle() };
    // 加固只读 fd_wal 会话已由私有 VFS 构造器锁定 SQLITE_OPEN_READ_ONLY + DEFENSIVE +
    // audit_sql_allowed（禁止一切 temp、视图与 DDL/DML），PRAGMA table_list 被白名单拒绝；
    // 在此严格限定条件下经 main.sqlite_master 核对真表身份，不放宽任何非加固连接。
    if crate::v3::is_hardened_readonly_session(db)
        && conn.is_readonly(rusqlite::MAIN_DB).unwrap_or(false)
        && sqlite_defensive_enabled(db)
        && unsafe { rusqlite::ffi::sqlite3_txn_state(db, std::ptr::null()) }
            == rusqlite::ffi::SQLITE_TXN_READ
        && unsafe { rusqlite::ffi::sqlite3_txn_state(db, c"main".as_ptr()) }
            == rusqlite::ffi::SQLITE_TXN_READ
    {
        return main_tables_present_in_master(conn, required);
    }
    fn table_list(
        conn: &Connection,
        schema: &str,
    ) -> Result<Vec<(String, String, String, i64, i64, i64)>, CodecError> {
        native_pragma_rows(
            conn,
            &format!("PRAGMA {schema}.table_list"),
            &["schema", "name", "type", "ncol", "wr", "strict"],
            |r| {
                Ok((
                    r.get(0)?,
                    r.get(1)?,
                    r.get(2)?,
                    r.get(3)?,
                    r.get(4)?,
                    r.get(5)?,
                ))
            },
        )
    }
    let Ok(main) = table_list(conn, "main") else {
        return false;
    };
    let Ok(temp) = table_list(conn, "temp") else {
        return false;
    };
    if !temp.iter().any(|r| {
        r.0 == "temp"
            && r.1 == "sqlite_temp_schema"
            && r.2 == "table"
            && r.3 == 5
            && r.4 == 0
            && r.5 == 0
    }) {
        return false;
    }
    if temp
        .iter()
        .any(|r| required.iter().any(|name| r.1.eq_ignore_ascii_case(name)))
    {
        return false;
    }
    required.iter().all(|name| {
        let mut found = main.iter().filter(|r| r.1.eq_ignore_ascii_case(name));
        matches!(
            (found.next(), found.next()),
            (Some(r), None) if r.0 == "main" && r.2 == "table"
        )
    })
}

fn native_insert_can_preserve(conn: &Connection) -> Result<bool, CodecError> {
    fn tables(
        conn: &Connection,
        schema: &str,
    ) -> Result<Vec<(String, String, String, i64, i64, i64)>, CodecError> {
        native_pragma_rows(
            conn,
            &format!("PRAGMA {schema}.table_list"),
            &["schema", "name", "type", "ncol", "wr", "strict"],
            |r| {
                Ok((
                    r.get(0)?,
                    r.get(1)?,
                    r.get(2)?,
                    r.get(3)?,
                    r.get(4)?,
                    r.get(5)?,
                ))
            },
        )
    }
    let main = tables(conn, "main")?;
    let temp = tables(conn, "temp")?;
    // 每个正常 temp.table_list 必含 schema 表，空结果不证明没有 TEMP 遮蔽。
    if !temp.iter().any(|r| {
        r.0 == "temp"
            && r.1 == "sqlite_temp_schema"
            && r.2 == "table"
            && r.3 == 5
            && r.4 == 0
            && r.5 == 0
    }) {
        return Err(storage_error("Native temp.table_list 缺少 schema 见证"));
    }
    let shadowed = temp.iter().any(|r| {
        r.1.eq_ignore_ascii_case("s_content_nodes") || r.1.eq_ignore_ascii_case("s_content_meta")
    });
    let normal = main
        .iter()
        .filter(|r| r.1.eq_ignore_ascii_case("s_content_nodes"))
        .collect::<Vec<_>>();
    if shadowed
        || normal.len() != 1
        || normal[0].0 != "main"
        || normal[0].1 != "s_content_nodes"
        || normal[0].2 != "table"
        || normal[0].3 != 3
        || normal[0].4 != 1
        || !matches!(normal[0].5, 0 | 1)
    {
        return Ok(false);
    }
    let columns: Vec<(i64, String, String, i64, Option<String>, i64, i64)> = native_pragma_rows(
        conn,
        "PRAGMA main.table_xinfo('s_content_nodes')",
        &[
            "cid",
            "name",
            "type",
            "notnull",
            "dflt_value",
            "pk",
            "hidden",
        ],
        |r| {
            Ok((
                r.get(0)?,
                r.get(1)?,
                r.get(2)?,
                r.get(3)?,
                r.get(4)?,
                r.get(5)?,
                r.get(6)?,
            ))
        },
    )?;
    let columns_ok = columns.len() == 3
        && columns
            .iter()
            .zip([
                (0, "digest", "BLOB", 1, 1),
                (1, "tag", "INTEGER", 1, 0),
                (2, "body", "BLOB", 1, 0),
            ])
            .all(|(r, expected)| {
                r.0 == expected.0
                    && r.1 == expected.1
                    && r.2.eq_ignore_ascii_case(expected.2)
                    && r.3 == expected.3
                    && r.4.is_none()
                    && r.5 == expected.4
                    && r.6 == 0
            });
    let foreign_keys: Vec<(
        i64,
        i64,
        String,
        Option<String>,
        Option<String>,
        String,
        String,
        String,
    )> = native_pragma_rows(
        conn,
        "PRAGMA main.foreign_key_list('s_content_nodes')",
        &[
            "id",
            "seq",
            "table",
            "from",
            "to",
            "on_update",
            "on_delete",
            "match",
        ],
        |r| {
            Ok((
                r.get(0)?,
                r.get(1)?,
                r.get(2)?,
                r.get(3)?,
                r.get(4)?,
                r.get(5)?,
                r.get(6)?,
                r.get(7)?,
            ))
        },
    )?;
    let indexes: Vec<(i64, String, i64, String, i64)> = native_pragma_rows(
        conn,
        "PRAGMA main.index_list('s_content_nodes')",
        &["seq", "name", "unique", "origin", "partial"],
        |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?)),
    )?;
    let mut indexes_ok = indexes.len() == 1;
    for index in indexes {
        indexes_ok &= index.0 == 0 && index.2 == 1 && index.3 == "pk" && index.4 == 0;
        // 名称由 SQLite 返回；字符串引用必须转义，不能拼成任意 SQL。
        let quoted = index.1.replace('\'', "''");
        let info: Vec<(i64, i64, Option<String>, i64, Option<String>, i64)> = native_pragma_rows(
            conn,
            &format!("PRAGMA main.index_xinfo('{quoted}')"),
            &["seqno", "cid", "name", "desc", "coll", "key"],
            |r| {
                Ok((
                    r.get(0)?,
                    r.get(1)?,
                    r.get(2)?,
                    r.get(3)?,
                    r.get(4)?,
                    r.get(5)?,
                ))
            },
        )?;
        indexes_ok &= info.len() == 3
            && info
                .iter()
                .zip([(0, 0, "digest", 1), (1, 1, "tag", 0), (2, 2, "body", 0)])
                .all(|(r, expected)| {
                    r.0 == expected.0
                        && r.1 == expected.1
                        && r.2.as_deref() == Some(expected.2)
                        && r.3 == 0
                        && r.4.as_deref() == Some("BINARY")
                        && r.5 == expected.3
                });
    }
    Ok(columns_ok && foreign_keys.is_empty() && indexes_ok)
}

fn native_insert_only_target(before: u64, after: u64, direct: u64) -> bool {
    direct == 1 && after.checked_sub(before) == Some(1)
}

/// #1394 Native prepare only: exclusive, snapshot-bound node-read phase. No SQL/connection
/// getter, Deref, savepoint, rollback or staged owner is exposed. Actual puts always stay cold.
#[cfg(feature = "s_incremental")]
pub(super) struct NativeReadLease<'lease, 'conn> {
    tx: &'lease mut Transaction<'conn>,
    work: Option<&'lease WorkScope>,
    material: SameMaterial,
    poisoned: bool,
    insert_can_preserve: bool,
    #[cfg(all(test, feature = "s_incremental"))]
    stage: Option<&'lease super::staged_nodes::StageOwner<'lease>>,
}
#[cfg(feature = "s_incremental")]
impl<'lease, 'conn> NativeReadLease<'lease, 'conn> {
    pub(super) fn new(tx: &'lease mut Transaction<'conn>) -> Result<Self, CodecError> {
        Self::new_admitted(tx, None)
    }
    pub(super) fn new_admitted(
        tx: &'lease mut Transaction<'conn>,
        work: Option<&'lease WorkScope>,
    ) -> Result<Self, CodecError> {
        if tx.is_autocommit() {
            return Err(storage_error("Native读取租约要求活动事务"));
        }
        let isolation: Vec<i64> =
            native_pragma_rows(tx, "PRAGMA read_uncommitted", &["read_uncommitted"], |r| {
                r.get(0)
            })?;
        if isolation.as_slice() != [0] {
            return Err(storage_error(
                "Native读取租约要求read_uncommitted=0；不修改配置",
            ));
        }
        ensure_format(tx)?;
        let insert_can_preserve = native_insert_can_preserve(tx)?;
        Ok(Self {
            tx,
            work,
            material: Default::default(),
            poisoned: false,
            insert_can_preserve,
            #[cfg(all(test, feature = "s_incremental"))]
            stage: None,
        })
    }
    #[cfg(all(test, feature = "s_incremental"))]
    pub(super) fn new_admitted_staged(
        tx: &'lease mut Transaction<'conn>,
        work: &'lease WorkScope,
        stage: &'lease super::staged_nodes::StageOwner<'lease>,
    ) -> Result<Self, CodecError> {
        stage.check_transaction(tx)?;
        if !stage
            .work()
            .is_some_and(|stage_work| std::ptr::eq(stage_work, work))
        {
            return Err(storage_error("暂存租约必须继承同一已签发工作域"));
        }
        let mut lease = Self::new_admitted(tx, Some(work))?;
        lease.stage = Some(stage);
        Ok(lease)
    }
    fn clear(&mut self) {
        self.material = SameMaterial::default();
    }
    fn check_live(&mut self) -> Result<(), CodecError> {
        if self.poisoned || self.tx.is_autocommit() {
            self.clear();
            self.poisoned = true;
            return Err(storage_error(
                "Native读取租约已失败或事务已结束；不得重试/回落",
            ));
        }
        Ok(())
    }
    fn current_checked(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<Option<s_content::job::CheckedFrame>, CodecError> {
        self.current_scoped(digest)
            .and_then(|f| f.map(s_content::job::ScopedFrame::into_frame).transpose())
    }
    fn current_scoped(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<Option<s_content::job::ScopedFrame>, CodecError> {
        self.check_live()?;
        let result = (|| {
            #[cfg(all(test, feature = "s_incremental"))]
            if let Some(stage) = self.stage {
                stage.check_transaction(self.tx)?;
            }
            if let Some((frame, _)) = self.material.frames.get(digest) {
                let (body, permit) = native_body_reserved(self.work, frame.body())?;
                let frame = frame.checked_same_material(digest, frame.tag(), body)?;
                #[cfg(all(test, feature = "s_incremental"))]
                if let Some(stage) = self.stage {
                    stage.check_original(digest, frame.tag(), frame.body())?;
                }
                return Ok(Some(s_content::job::ScopedFrame::new(frame, permit)));
            }
            match read_material_reserved(self.tx, digest, self.work)? {
                Some((tag, body, permit)) => {
                    let frame = self.material.check_with_limits_admitted(
                        digest,
                        tag,
                        body,
                        SAME_MATERIAL_BYTES,
                        SAME_MATERIAL_ENTRIES,
                        self.work,
                    )?;
                    #[cfg(all(test, feature = "s_incremental"))]
                    if let Some(stage) = self.stage {
                        stage.check_original(digest, frame.tag(), frame.body())?;
                    }
                    Ok(Some(s_content::job::ScopedFrame::new(frame, permit)))
                }
                None => {
                    #[cfg(all(test, feature = "s_incremental"))]
                    if let Some(stage) = self.stage {
                        return stage.read_scoped(digest);
                    }
                    Ok(None)
                }
            }
        })();
        if result.is_err() {
            self.clear();
            self.poisoned = true;
            #[cfg(all(test, feature = "s_incremental"))]
            if let Some(stage) = self.stage {
                stage.reject_after_error();
            }
        }
        result
    }
}
#[cfg(feature = "s_incremental")]
impl NodeSource for NativeReadLease<'_, '_> {
    fn read_scoped(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<s_content::job::ScopedNodeRead, CodecError> {
        self.checked_read_scoped(digest)
            .map(s_content::job::ScopedNodeRead::from_checked)
    }

    fn checked_read_scoped(
        &mut self,
        d: &NodeDigest,
    ) -> Result<Option<s_content::job::ScopedFrame>, CodecError> {
        self.current_scoped(d)
    }
    fn codec_work(&self) -> Option<&WorkScope> {
        self.work
    }
    fn read(&mut self, digest: &NodeDigest) -> Result<NodeRead, CodecError> {
        self.current_checked(digest).map(|frame| match frame {
            None => NodeRead::Missing,
            Some(frame) => {
                let (tag, body) = frame.into_parts();
                NodeRead::Found { tag, body }
            }
        })
    }
    fn checked_read(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<Option<s_content::job::CheckedFrame>, CodecError> {
        self.current_checked(digest)
    }
}
#[cfg(feature = "s_incremental")]
impl NodeSink for NativeReadLease<'_, '_> {
    fn codec_sink_work(&self) -> Option<&WorkScope> {
        self.work
    }
    fn put(&mut self, digest: NodeDigest, tag: u8, body: &[u8]) -> Result<(), CodecError> {
        self.check_live()?;
        #[cfg(all(test, feature = "s_incremental"))]
        if let Some(stage) = self.stage {
            let result = (|| {
                stage.check_transaction(self.tx)?;
                TxStore::new_with_stage(self.tx, Some(stage))?
                    .with_work(self.work)
                    .put(digest, tag, body)
            })();
            if result.is_err() {
                self.clear();
                self.poisoned = true;
            }
            // SQL未变：SameMaterial只持真实SQL素材，绝不缓存overlay。
            return result;
        }
        // Private short reborrow avoids a self-referential &mut Transaction + TxStore pair.
        // Constructor already checked the format once, exactly as original TxStore::new does.
        let material = &mut self.material;
        let tx = &*self.tx;
        let preserve = self.insert_can_preserve;
        let mut parked = None;
        let result = TxStore {
            tx,
            work: self.work,
            read_stmt: None,
            use_owned_stmt: false,
            #[cfg(all(test, feature = "s_incremental"))]
            stage: None,
        }
        .put_before_write(digest, tag, body, || {
            let mut old = std::mem::take(material);
            if preserve {
                // PK REPLACE 隐式删除不计入 total_changes；唯一冲突键限定为 digest，
                // 因而即使 authorizer 将现有目标读成 Missing，也绝不恢复目标旧素材。
                if let Some((_, capacity)) = old.frames.remove(&digest) {
                    old.retained_capacity -= capacity;
                }
                parked = Some((old, tx.total_changes()));
            }
        });
        if result.is_ok() {
            if let Some((old, before)) = parked {
                let after = tx.total_changes();
                let direct = tx.changes();
                if native_insert_only_target(before, after, direct) {
                    self.material = old;
                }
            }
        }
        if result.is_err() {
            self.clear();
            self.poisoned = true;
        }
        result
    }
}

// Fixed publication operations only. No connection/SQL getter is exposed to the caller.
#[cfg(feature = "s_incremental")]
pub(super) fn publication_insert_gate(tx: &mut Transaction<'_>) -> Result<bool, CodecError> {
    let lease = NativeReadLease::new(tx)?;
    Ok(lease.insert_can_preserve)
}
#[cfg(feature = "s_incremental")]
pub(super) fn publication_read_checked(
    tx: &Transaction<'_>,
    digest: &NodeDigest,
    work: Option<&WorkScope>,
) -> Result<Option<s_content::job::ScopedFrame>, CodecError> {
    read_checked_node_scoped(tx, digest, work)
}
#[cfg(feature = "s_incremental")]
pub(super) enum PublicationPutEffect {
    Noop,
    InsertPreservingBase,
    Unknown,
}
#[cfg(feature = "s_incremental")]
pub(super) fn publication_put(
    tx: &Transaction<'_>,
    insert_can_preserve: bool,
    digest: NodeDigest,
    tag: u8,
    body: &[u8],
    work: Option<&WorkScope>,
    #[cfg(all(test, feature = "s_incremental"))] stage: Option<
        &super::staged_nodes::StageOwner<'_>,
    >,
) -> Result<PublicationPutEffect, CodecError> {
    let mut before_write = None;
    TxStore {
        tx,
        work,
        read_stmt: None,
        use_owned_stmt: false,
        #[cfg(all(test, feature = "s_incremental"))]
        stage,
    }
    .put_before_write(digest, tag, body, || {
        before_write = Some(tx.total_changes())
    })?;
    // staged：SQL 缺该节点时 put 只进暂存、不碰 SQL，基底原件不变；可达闭包由 Commit 的 Final cut 落盘。
    #[cfg(all(test, feature = "s_incremental"))]
    if stage.is_some() && before_write.is_some() {
        return Ok(PublicationPutEffect::Noop);
    }
    Ok(match before_write {
        None => PublicationPutEffect::Noop,
        Some(before)
            if insert_can_preserve
                && native_insert_only_target(before, tx.total_changes(), tx.changes()) =>
        {
            PublicationPutEffect::InsertPreservingBase
        }
        Some(_) => PublicationPutEffect::Unknown,
    })
}

pub(super) struct TxStore<'a, 'conn> {
    tx: &'a Transaction<'conn>,
    work: Option<&'a WorkScope>,
    read_stmt: Option<OwnedReadStmt>,
    use_owned_stmt: bool,
    #[cfg(all(test, feature = "s_incremental"))]
    stage: Option<&'a super::staged_nodes::StageOwner<'a>>,
}

impl<'a, 'conn> TxStore<'a, 'conn> {
    pub(super) fn with_work(mut self, work: Option<&'a WorkScope>) -> Self {
        self.work = work;
        self
    }
    pub(super) fn new(tx: &'a Transaction<'conn>) -> Result<Self, CodecError> {
        ensure_format(tx)?;
        Ok(Self {
            tx,
            work: None,
            read_stmt: None,
            use_owned_stmt: true,
            #[cfg(all(test, feature = "s_incremental"))]
            stage: None,
        })
    }
    #[cfg(all(test, feature = "s_incremental"))]
    pub(super) fn new_with_stage(
        tx: &'a Transaction<'conn>,
        stage: Option<&'a super::staged_nodes::StageOwner<'a>>,
    ) -> Result<Self, CodecError> {
        let mut store = Self::new(tx)?;
        if let Some(owner) = stage {
            owner.check_transaction(tx)?;
        }
        store.stage = stage;
        Ok(store)
    }
}

impl NodeSource for TxStore<'_, '_> {
    fn read_scoped(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<s_content::job::ScopedNodeRead, CodecError> {
        self.checked_read_scoped(digest)
            .map(s_content::job::ScopedNodeRead::from_checked)
    }

    fn checked_read_scoped(
        &mut self,
        d: &NodeDigest,
    ) -> Result<Option<s_content::job::ScopedFrame>, CodecError> {
        let result = (|| {
            #[cfg(all(test, feature = "s_incremental"))]
            if let Some(stage) = self.stage {
                stage.check_transaction(self.tx)?;
            }
            let work = self.work;
            let current = OwnedReadStmt::query_raw_or_reprepare(
                &mut self.read_stmt,
                self.tx,
                d,
                |tag_i64, bytes| {
                    // 保持与 read_material_reserved 一致的错误优先级与读取登记顺序：
                    // 先完成预算预留与正文复制，再核 tag 范围、记 RUNTIME_READS、最后核 F。
                    let (body, permit) = if work.is_some() {
                        native_body_reserved(work, bytes)?
                    } else {
                        (bytes.to_vec(), None)
                    };
                    let tag = u8::try_from(tag_i64)
                        .map_err(|_| CodecError::new(code::NODE_DIGEST, "节点 tag 超过一个字节"))?;
                    #[cfg(all(test, feature = "s_incremental"))]
                    RUNTIME_READS.with(|reads| {
                        if let Some(reads) = reads.borrow_mut().as_mut() {
                            reads.insert(*d);
                        }
                    });
                    let frame = s_content::job::CheckedFrame::checked(d, tag, body)?;
                    Ok(s_content::job::ScopedFrame::new(frame, permit))
                },
            )?;
            #[cfg(all(test, feature = "s_incremental"))]
            if let Some(stage) = self.stage {
                if let Some(frame) = &current {
                    stage.check_original(d, frame.tag(), frame.body())?;
                } else {
                    return stage.read_scoped(d);
                }
            }
            Ok(current)
        })();
        #[cfg(all(test, feature = "s_incremental"))]
        if result.is_err() {
            if let Some(stage) = self.stage {
                stage.reject_after_error();
            }
        }
        result
    }
    fn codec_work(&self) -> Option<&WorkScope> {
        self.work
    }
    fn read(&mut self, digest: &NodeDigest) -> Result<NodeRead, CodecError> {
        self.checked_read(digest).map(|frame| match frame {
            None => NodeRead::Missing,
            Some(frame) => {
                let (tag, body) = frame.into_parts();
                NodeRead::Found { tag, body }
            }
        })
    }
    fn checked_read(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<Option<s_content::job::CheckedFrame>, CodecError> {
        self.checked_read_scoped(digest).and_then(|frame| {
            frame
                .map(s_content::job::ScopedFrame::into_frame)
                .transpose()
        })
    }
}

impl TxStore<'_, '_> {
    fn put_before_write(
        &mut self,
        digest: NodeDigest,
        tag: u8,
        body: &[u8],
        before_write: impl FnOnce(),
    ) -> Result<(), CodecError> {
        let result = self.put_before_write_inner(digest, tag, body, before_write);
        #[cfg(all(test, feature = "s_incremental"))]
        if result.is_err() {
            if let Some(stage) = self.stage {
                stage.reject_after_error();
            }
        }
        result
    }
    fn put_before_write_inner(
        &mut self,
        digest: NodeDigest,
        tag: u8,
        body: &[u8],
        before_write: impl FnOnce(),
    ) -> Result<(), CodecError> {
        check_digest(&digest, tag, body)?;
        #[cfg(all(test, feature = "s_incremental"))]
        if let Some(stage) = self.stage {
            stage.check_transaction(self.tx)?;
            stage.check_original(&digest, tag, body)?;
        }
        #[cfg(feature = "s_incremental")]
        let before = self.tx.total_changes();
        let stage_absent = {
            #[cfg(all(test, feature = "s_incremental"))]
            {
                self.stage.is_none()
            }
            #[cfg(not(all(test, feature = "s_incremental")))]
            {
                true
            }
        };
        let found_existing = if self.work.is_none() && stage_absent && self.use_owned_stmt {
            OwnedReadStmt::query_or_reprepare(
                &mut self.read_stmt,
                self.tx,
                &digest,
                |cur_tag, cur_bytes| {
                    // 零拷贝校验既存行原件：仍严格执行第二次 F，仅省去临时 Vec<u8> 堆分配。
                    check_digest(&digest, cur_tag, cur_bytes)?;
                    if cur_tag != tag || cur_bytes != body {
                        return Err(CodecError::new(
                            code::NODE_DIGEST,
                            "同摘要异原件：保留旧节点并拒绝写入",
                        ));
                    }
                    Ok(())
                },
            )?
            .is_some()
        } else if self.work.is_none() && stage_absent {
            #[cfg(test)]
            SQL_READS.with(|calls| calls.set(calls.get() + 1));
            let check_nomem = || -> Result<(), CodecError> {
                // SAFETY：仅查询当前连接的只读错误码以捕捉 SQLITE_NOMEM，不改连接状态。
                let code = unsafe { rusqlite::ffi::sqlite3_errcode(self.tx.handle()) };
                if code & 255 == rusqlite::ffi::SQLITE_NOMEM {
                    return Err(storage_error(rusqlite::Error::SqliteFailure(
                        rusqlite::ffi::Error::new(code),
                        None,
                    )));
                }
                Ok(())
            };
            let mut stmt = self
                .tx
                .prepare_cached(READ_NODE_SQL)
                .map_err(storage_error)?;
            let mut rows = stmt.query(params![&digest[..]]).map_err(storage_error)?;
            match rows.next().map_err(storage_error)? {
                Some(row) => {
                    let cur_tag_i64 = match row.get_ref(0).map_err(storage_error)? {
                        rusqlite::types::ValueRef::Integer(v) => v,
                        other => {
                            check_nomem()?;
                            return Err(storage_error(rusqlite::Error::InvalidColumnType(
                                0,
                                String::new(),
                                other.data_type(),
                            )));
                        }
                    };
                    let cur_bytes = match row.get_ref(1).map_err(storage_error)? {
                        rusqlite::types::ValueRef::Blob(b) => b,
                        other => {
                            check_nomem()?;
                            return Err(storage_error(rusqlite::Error::InvalidColumnType(
                                1,
                                String::new(),
                                other.data_type(),
                            )));
                        }
                    };
                    check_nomem()?;
                    let cur_tag = u8::try_from(cur_tag_i64)
                        .map_err(|_| CodecError::new(code::NODE_DIGEST, "节点 tag 超过一个字节"))?;
                    #[cfg(all(test, feature = "s_incremental"))]
                    RUNTIME_READS.with(|reads| {
                        if let Some(reads) = reads.borrow_mut().as_mut() {
                            reads.insert(digest);
                        }
                    });
                    // 零拷贝校验既存行原件：仍严格执行第二次 F，仅省去临时 Vec<u8> 堆分配。
                    check_digest(&digest, cur_tag, cur_bytes)?;
                    if cur_tag != tag || cur_bytes != body {
                        return Err(CodecError::new(
                            code::NODE_DIGEST,
                            "同摘要异原件：保留旧节点并拒绝写入",
                        ));
                    }
                    true
                }
                None => false,
            }
        } else {
            match read_checked_node_scoped(self.tx, &digest, self.work)? {
                Some(frame) => {
                    if frame.tag() != tag || frame.body() != body {
                        return Err(CodecError::new(
                            code::NODE_DIGEST,
                            "同摘要异原件：保留旧节点并拒绝写入",
                        ));
                    }
                    true
                }
                None => false,
            }
        };
        #[cfg(feature = "s_incremental")]
        let inserted = !found_existing;
        if !found_existing {
            before_write();
            #[cfg(all(test, feature = "s_incremental"))]
            if let Some(stage) = self.stage {
                return stage.put_new(digest, tag, body);
            }
            self.tx
                .prepare_cached("INSERT INTO s_content_nodes(digest, tag, body) VALUES(?1, ?2, ?3)")
                .map_err(storage_error)?
                .execute(params![&digest[..], i64::from(tag), body])
                .map_err(storage_error)?;
        }
        #[cfg(feature = "s_incremental")]
        crate::v3::audit_owner::note_persisted_node(self.tx, digest, before, inserted);
        Ok(())
    }
}

/// #1875：独占事务内 F 重核原件缓存（不改变 `TxStore` 行为，不跳过 `F`）。
/// 独占借用 `&mut Transaction`，编译期阻断作用域内绕过本类型执行 SAVEPOINT/ROLLBACK/DDL/authorizer；
/// 每次命中仍重新执行 `CheckedFrame::checked`（完整 SHA-256 `F`），仅免除重复 SQLite SELECT；
/// 内部散列表使用标准 `RandomState`，不做核验前快哈希；受 `read_uncommitted=0`、`!is_autocommit()`、
/// `total_changes`、`SQLITE_FCNTL_DATA_VERSION`、`sqlite3_expired` 与 `insert_can_preserve` 共同门控。
#[cfg(feature = "s_incremental")]
const TX_MATERIAL_BYTES: usize = 64 << 20;
#[cfg(feature = "s_incremental")]
const TX_MATERIAL_ENTRIES: usize = 262_144;
#[cfg(feature = "s_incremental")]
const TX_MATERIAL_OVERHEAD: usize = 96;

#[cfg(feature = "s_incremental")]
pub(super) struct TxMaterialStore<'a, 'conn> {
    // 声明在 tx 之前：按字段顺序先 finalize 语句再释放事务借用。
    read_stmt: Option<OwnedReadStmt>,
    tx: &'a mut Transaction<'conn>,
    gate: WritePreservationGate,
    bypass_read_cache: bool,
    batch_depth: usize,
    frames: hashbrown::HashMap<NodeDigest, (u8, s_content::job::SharedBytes), DigestBuildHasher>,
    bytes: usize,
}

#[cfg(feature = "s_incremental")]
impl<'a, 'conn> TxMaterialStore<'a, 'conn> {
    pub(super) fn new(tx: &'a mut Transaction<'conn>) -> Result<Self, CodecError> {
        ensure_format(tx)?;
        let mut gate = WritePreservationGate::probe(tx);
        let read_stmt = if gate.enabled {
            match OwnedReadStmt::prepare(tx) {
                Ok(stmt) => Some(stmt),
                Err(_) => {
                    gate.disable();
                    None
                }
            }
        } else {
            None
        };
        Ok(Self {
            read_stmt,
            tx,
            gate,
            bypass_read_cache: false,
            batch_depth: 0,
            frames: hashbrown::HashMap::with_hasher(DigestBuildHasher::default()),
            bytes: 0,
        })
    }

    /// 阶段内绕过读缓存直接冷读 SQLite，同时保留并继续维护已写/已读原件缓存供后续阶段复用。
    pub(super) fn set_bypass_read_cache(&mut self, bypass: bool) {
        self.bypass_read_cache = bypass;
        if bypass {
            self.batch_depth = 0;
        }
    }

    fn clear_cache(&mut self) {
        self.frames.clear();
        self.bytes = 0;
        self.batch_depth = 0;
        self.gate.read_stmt = 0;
    }

    fn gate_ok(&mut self) -> bool {
        let ok = self.gate.check_owned(self.tx, self.read_stmt.as_ref());
        if !ok && !self.frames.is_empty() {
            self.clear_cache();
        }
        ok
    }

    fn keep_shared_bytes(
        &mut self,
        digest: &NodeDigest,
        tag: u8,
        body: s_content::job::SharedBytes,
    ) {
        if !self.gate.enabled
            || self.tx.is_autocommit()
            || self.tx.total_changes() != self.gate.expected_changes
        {
            return;
        }
        let bytes = body.as_slice().len() + TX_MATERIAL_OVERHEAD;
        if self.frames.len() >= TX_MATERIAL_ENTRIES
            || self.bytes.saturating_add(bytes) > TX_MATERIAL_BYTES
            || self.frames.contains_key(digest)
        {
            return;
        }
        if self.frames.try_reserve(1).is_err() {
            return;
        }
        self.frames.insert(*digest, (tag, body));
        self.bytes += bytes;
    }
    fn keep_raw(&mut self, digest: &NodeDigest, tag: u8, body_slice: &[u8]) {
        if !self.gate.enabled
            || self.tx.is_autocommit()
            || self.tx.total_changes() != self.gate.expected_changes
        {
            return;
        }
        let bytes = body_slice.len() + TX_MATERIAL_OVERHEAD;
        if self.frames.len() >= TX_MATERIAL_ENTRIES
            || self.bytes.saturating_add(bytes) > TX_MATERIAL_BYTES
            || self.frames.contains_key(digest)
        {
            return;
        }
        let Some(body) = s_content::job::SharedBytes::try_from_slice(body_slice) else {
            return;
        };
        if self.frames.try_reserve(1).is_err() {
            return;
        }
        self.frames.insert(*digest, (tag, body));
        self.bytes += bytes;
    }

    /// 只执行白名单里的固定只读 SQL；不暴露 `&Transaction`，仍经 `CheckedStatement::prepare` 核 `sqlite3_stmt_readonly`。
    pub(super) fn prepare_readonly(
        &self,
        query: SnapshotQuery,
    ) -> rusqlite::Result<newchan_rust::sqlite_checked::CheckedStatement<'_>> {
        newchan_rust::sqlite_checked::CheckedStatement::prepare(self.tx, query.sql)
    }

    /// 复用同一事务缓存跨越阶段边界时，按原 `TxStore::new` / `TxMaterialStore::new` 边界复核格式登记。
    pub(super) fn recheck_format(&self) -> Result<(), CodecError> {
        ensure_format(self.tx)
    }

    #[cfg(test)]
    pub(super) fn trace_s4_window(&self, boundary: &'static str, ok: Option<bool>) {
        match ok {
            None => crate::v3::diagnostic_s4_read_trace::begin(self.tx, boundary),
            Some(is_ok) => crate::v3::diagnostic_s4_read_trace::audit_window(
                self.tx,
                boundary,
                "end",
                if is_ok { "ok" } else { "error" },
            ),
        }
    }
}

#[cfg(feature = "s_incremental")]
impl NodeSource for TxMaterialStore<'_, '_> {
    fn allow_verified_read_dedupe(&self) -> bool {
        self.gate.enabled
    }

    fn enter_read_batch(&mut self) -> bool {
        if self.bypass_read_cache || self.frames.is_empty() {
            return false;
        }
        if self.batch_depth == 0 && !self.gate_ok() {
            return false;
        }
        match self.batch_depth.checked_add(1) {
            Some(next) => {
                self.batch_depth = next;
                true
            }
            None => false,
        }
    }

    fn leave_read_batch(&mut self) {
        self.batch_depth = self.batch_depth.saturating_sub(1);
    }

    fn read_scoped(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<s_content::job::ScopedNodeRead, CodecError> {
        self.checked_read_scoped(digest)
            .map(s_content::job::ScopedNodeRead::from_checked)
    }

    fn checked_read_scoped(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<Option<s_content::job::ScopedFrame>, CodecError> {
        if self.batch_depth > 0 {
            if !self.bypass_read_cache {
                if let Some((tag, body)) = self.frames.get(digest) {
                    let shared = s_content::job::SharedCheckedFrame::checked_from_shared(
                        digest,
                        *tag,
                        body.clone(),
                    )?;
                    return Ok(Some(s_content::job::ScopedFrame::from_shared(shared, None)));
                }
            }
            self.batch_depth = 0;
        }
        if !self.bypass_read_cache && !self.frames.is_empty() && self.gate_ok() {
            if let Some((tag, body)) = self.frames.get(digest) {
                let shared = s_content::job::SharedCheckedFrame::checked_from_shared(
                    digest,
                    *tag,
                    body.clone(),
                )?;
                return Ok(Some(s_content::job::ScopedFrame::from_shared(shared, None)));
            }
        }
        // 在可能重编 read_stmt 之前先核门，避免 DDL/temp 遮蔽导致旧语句过期被静默重编掩盖。
        if self.gate.enabled {
            let _ = self.gate_ok();
        }
        let want_cache = self.gate.enabled
            && self.frames.len() < TX_MATERIAL_ENTRIES
            && !self.frames.contains_key(digest);
        let res = OwnedReadStmt::query_or_reprepare(
            &mut self.read_stmt,
            self.tx,
            digest,
            |tag, bytes| {
                if want_cache {
                    match s_content::job::SharedCheckedFrame::try_checked_or_owned(
                        digest, tag, bytes,
                    )? {
                        Ok(shared) => Ok(s_content::job::ScopedFrame::from_shared(shared, None)),
                        Err(frame) => Ok(s_content::job::ScopedFrame::new(frame, None)),
                    }
                } else {
                    let frame = s_content::job::CheckedFrame::checked(digest, tag, bytes.to_vec())?;
                    Ok(s_content::job::ScopedFrame::new(frame, None))
                }
            },
        );
        match res {
            Ok(Some(ref scoped)) => {
                if want_cache && self.gate_ok() {
                    if let Some(shared) =
                        s_content::job::SharedCheckedFrame::try_from_scoped(scoped)
                    {
                        self.keep_shared_bytes(digest, shared.tag(), shared.shared_bytes());
                    }
                }
                res
            }
            Ok(None) => Ok(None),
            Err(e) => {
                self.clear_cache();
                self.gate.disable();
                Err(e)
            }
        }
    }

    fn with_checked_read_slice(
        &mut self,
        digest: &NodeDigest,
        visit: &mut dyn FnMut(u8, &[u8]) -> Result<(), CodecError>,
    ) -> Result<bool, CodecError> {
        if self.batch_depth > 0 {
            if !self.bypass_read_cache {
                if let Some((tag, body)) = self.frames.get(digest) {
                    let tag = *tag;
                    let slice = body.as_slice();
                    s_content::job::CheckedNodeUsage::checked(digest, tag, slice)?;
                    visit(tag, slice)?;
                    return Ok(true);
                }
            }
            self.batch_depth = 0;
        }
        if !self.bypass_read_cache && !self.frames.is_empty() && self.gate_ok() {
            if let Some((tag, body)) = self.frames.get(digest) {
                let tag = *tag;
                let slice = body.as_slice();
                s_content::job::CheckedNodeUsage::checked(digest, tag, slice)?;
                visit(tag, slice)?;
                return Ok(true);
            }
        }
        // 在可能重编 read_stmt 之前先核门，避免 DDL/temp 遮蔽导致旧语句过期被静默重编掩盖。
        if self.gate.enabled {
            let _ = self.gate_ok();
        }
        let want_cache = self.gate.enabled
            && self.frames.len() < TX_MATERIAL_ENTRIES
            && self.bytes < TX_MATERIAL_BYTES
            && !self.frames.contains_key(digest);
        let bytes_room = TX_MATERIAL_BYTES.saturating_sub(self.bytes);
        enum TxSliceMiss {
            Shared {
                tag: u8,
                bytes: s_content::job::SharedBytes,
            },
            Inline {
                tag: u8,
                bytes: InlineBytes,
            },
        }
        let res = OwnedReadStmt::query_or_reprepare(
            &mut self.read_stmt,
            self.tx,
            digest,
            |tag, bytes| {
                s_content::job::CheckedNodeUsage::checked(digest, tag, bytes)?;
                if want_cache && bytes.len().saturating_add(TX_MATERIAL_OVERHEAD) <= bytes_room {
                    if let Some(shared) = s_content::job::SharedBytes::try_from_slice(bytes) {
                        return Ok(TxSliceMiss::Shared { tag, bytes: shared });
                    }
                }
                Ok(TxSliceMiss::Inline {
                    tag,
                    bytes: InlineBytes::from_slice(bytes),
                })
            },
        );
        match res {
            Ok(Some(miss)) => {
                match miss {
                    TxSliceMiss::Shared { tag, bytes } => {
                        if want_cache && self.gate_ok() {
                            self.keep_shared_bytes(digest, tag, bytes.clone());
                        }
                        visit(tag, bytes.as_slice())?;
                    }
                    TxSliceMiss::Inline { tag, bytes } => {
                        visit(tag, bytes.as_slice())?;
                    }
                }
                Ok(true)
            }
            Ok(None) => Ok(false),
            Err(e) => {
                self.clear_cache();
                self.gate.disable();
                Err(e)
            }
        }
    }

    fn read(&mut self, digest: &NodeDigest) -> Result<NodeRead, CodecError> {
        self.checked_read(digest).map(|frame| match frame {
            None => NodeRead::Missing,
            Some(frame) => {
                let (tag, body) = frame.into_parts();
                NodeRead::Found { tag, body }
            }
        })
    }

    fn checked_read(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<Option<s_content::job::CheckedFrame>, CodecError> {
        self.checked_read_scoped(digest).and_then(|frame| {
            frame
                .map(s_content::job::ScopedFrame::into_frame)
                .transpose()
        })
    }
}

#[cfg(feature = "s_incremental")]
impl NodeSink for TxMaterialStore<'_, '_> {
    fn put(&mut self, digest: NodeDigest, tag: u8, body: &[u8]) -> Result<(), CodecError> {
        self.batch_depth = 0;
        if let Some((_, old_body)) = self.frames.remove(&digest) {
            self.bytes = self
                .bytes
                .saturating_sub(old_body.as_slice().len() + TX_MATERIAL_OVERHEAD);
        }
        // 在 TxStore 可能重编 read_stmt 之前先核门，避免 DDL/temp 遮蔽导致旧语句过期被掩盖。
        if self.gate.enabled {
            let _ = self.gate_ok();
        }
        let tx = &*self.tx;
        let mut wrote_before: Option<u64> = None;
        let mut tx_store = TxStore {
            tx,
            work: None,
            read_stmt: self.read_stmt.take(),
            use_owned_stmt: true,
            #[cfg(all(test, feature = "s_incremental"))]
            stage: None,
        };
        let result = tx_store.put_before_write(digest, tag, body, || {
            wrote_before = Some(tx.total_changes());
        });
        self.read_stmt = tx_store.read_stmt.take();
        self.gate.note_put(self.tx, wrote_before, result.is_ok());
        if !self.gate.enabled || !self.gate_ok() {
            self.clear_cache();
        } else if result.is_ok() {
            // 新写行与已由 put_before_write 复核 F 且同原件的既存行均保留至事务级缓存。
            self.keep_raw(&digest, tag, body);
        }
        result
    }
}

impl NodeSink for TxStore<'_, '_> {
    fn codec_sink_work(&self) -> Option<&WorkScope> {
        self.work
    }
    fn put(&mut self, digest: NodeDigest, tag: u8, body: &[u8]) -> Result<(), CodecError> {
        self.put_before_write(digest, tag, body, || {})
    }
}

/// 独占事务写后不篡改既有节点的门控状态，供 `TxPublicMemoStore` 在跨 `put` 复用
/// `AuditPublicMemo` 时复核：要求 `!is_autocommit()`、`read_uncommitted=0`、
/// `native_insert_can_preserve`、`SQLITE_FCNTL_DATA_VERSION`、无 `temp.s_content_nodes` 遮蔽、
/// 每次真实 `INSERT` 满足 `native_insert_only_target` 且 `READ_NODE_SQL` 语句未失效。
struct WritePreservationGate {
    insert_can_preserve: bool,
    enabled: bool,
    expected_changes: u64,
    data_version: Option<u32>,
    read_stmt: usize,
}

impl WritePreservationGate {
    fn probe(tx: &Transaction<'_>) -> Self {
        let mut enabled = !tx.is_autocommit();
        let mut insert_can_preserve = false;
        let mut data_version = None;
        if enabled {
            match native_pragma_rows(tx, "PRAGMA read_uncommitted", &["read_uncommitted"], |r| {
                r.get::<_, i64>(0)
            }) {
                Ok(iso) if iso.as_slice() == [0] => match native_insert_can_preserve(tx) {
                    Ok(true) => {
                        insert_can_preserve = true;
                    }
                    Ok(false) | Err(_) => {
                        enabled = false;
                    }
                },
                Ok(_) | Err(_) => {
                    enabled = false;
                }
            }
        }
        if enabled {
            use rusqlite::ffi;
            let db = unsafe { tx.handle() };
            let mut ver: u32 = 0;
            let rc = unsafe {
                ffi::sqlite3_file_control(
                    db,
                    c"main".as_ptr(),
                    ffi::SQLITE_FCNTL_DATA_VERSION,
                    (&mut ver as *mut u32).cast(),
                )
            };
            let shadowed = unsafe {
                ffi::sqlite3_table_column_metadata(
                    db,
                    c"temp".as_ptr(),
                    c"s_content_nodes".as_ptr(),
                    std::ptr::null(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                )
            } == ffi::SQLITE_OK;
            if rc == ffi::SQLITE_OK && !shadowed {
                data_version = Some(ver);
            } else {
                enabled = false;
            }
        }
        Self {
            insert_can_preserve,
            enabled,
            expected_changes: tx.total_changes(),
            data_version,
            read_stmt: 0,
        }
    }

    fn disable(&mut self) {
        self.enabled = false;
        self.read_stmt = 0;
    }

    #[cfg(feature = "s_incremental")]
    fn check_owned(&mut self, tx: &Transaction<'_>, stmt: Option<&OwnedReadStmt>) -> bool {
        if !self.enabled || tx.is_autocommit() || tx.total_changes() != self.expected_changes {
            self.read_stmt = 0;
            return false;
        }
        use rusqlite::ffi;
        let db = unsafe { tx.handle() };
        let Some(expected_ver) = self.data_version else {
            self.disable();
            return false;
        };
        let mut ver: u32 = 0;
        let rc = unsafe {
            ffi::sqlite3_file_control(
                db,
                c"main".as_ptr(),
                ffi::SQLITE_FCNTL_DATA_VERSION,
                (&mut ver as *mut u32).cast(),
            )
        };
        if rc != ffi::SQLITE_OK || ver != expected_ver {
            self.disable();
            return false;
        }
        let Some(stmt) = stmt else {
            self.disable();
            return false;
        };
        if stmt.is_expired() {
            self.disable();
            return false;
        }
        true
    }

    #[cfg(any(not(feature = "s_incremental"), test))]
    fn check(&mut self, tx: &Transaction<'_>, require_live_stmt: bool) -> bool {
        if !self.enabled || tx.is_autocommit() || tx.total_changes() != self.expected_changes {
            self.read_stmt = 0;
            return false;
        }
        use rusqlite::ffi;
        let db = unsafe { tx.handle() };
        let Some(expected_ver) = self.data_version else {
            self.disable();
            return false;
        };
        let mut ver: u32 = 0;
        let rc = unsafe {
            ffi::sqlite3_file_control(
                db,
                c"main".as_ptr(),
                ffi::SQLITE_FCNTL_DATA_VERSION,
                (&mut ver as *mut u32).cast(),
            )
        };
        if rc != ffi::SQLITE_OK || ver != expected_ver {
            self.disable();
            return false;
        }
        let mut live_stmt: usize = 0;
        let cached_stmt = self.read_stmt;
        let mut stmt = unsafe { ffi::sqlite3_next_stmt(db, std::ptr::null_mut()) };
        while !stmt.is_null() {
            if unsafe { ffi::sqlite3_expired(stmt) } != 0 {
                let sql = unsafe { ffi::sqlite3_sql(stmt) };
                if !sql.is_null()
                    && unsafe { std::ffi::CStr::from_ptr(sql) }.to_bytes()
                        == READ_NODE_SQL.as_bytes()
                {
                    self.disable();
                    return false;
                }
            } else if cached_stmt != 0 && stmt as usize == cached_stmt {
                let sql = unsafe { ffi::sqlite3_sql(stmt) };
                if !sql.is_null()
                    && unsafe { std::ffi::CStr::from_ptr(sql) }.to_bytes()
                        == READ_NODE_SQL.as_bytes()
                {
                    live_stmt = cached_stmt;
                }
            } else if cached_stmt == 0 && live_stmt == 0 {
                let sql = unsafe { ffi::sqlite3_sql(stmt) };
                if !sql.is_null()
                    && unsafe { std::ffi::CStr::from_ptr(sql) }.to_bytes()
                        == READ_NODE_SQL.as_bytes()
                {
                    live_stmt = stmt as usize;
                }
            }
            stmt = unsafe { ffi::sqlite3_next_stmt(db, stmt) };
        }
        if live_stmt == 0 && cached_stmt != 0 {
            let mut stmt = unsafe { ffi::sqlite3_next_stmt(db, std::ptr::null_mut()) };
            while !stmt.is_null() {
                if unsafe { ffi::sqlite3_expired(stmt) } == 0 {
                    let sql = unsafe { ffi::sqlite3_sql(stmt) };
                    if !sql.is_null()
                        && unsafe { std::ffi::CStr::from_ptr(sql) }.to_bytes()
                            == READ_NODE_SQL.as_bytes()
                    {
                        live_stmt = stmt as usize;
                        break;
                    }
                }
                stmt = unsafe { ffi::sqlite3_next_stmt(db, stmt) };
            }
        }
        if require_live_stmt && live_stmt == 0 {
            self.read_stmt = 0;
            return false;
        }
        if live_stmt != 0 {
            self.read_stmt = live_stmt;
        }
        true
    }

    fn note_put(&mut self, tx: &Transaction<'_>, wrote_before: Option<u64>, ok: bool) {
        if !ok {
            self.disable();
            self.expected_changes = tx.total_changes();
            return;
        }
        match wrote_before {
            Some(before) => {
                let preserve = self.enabled
                    && self.insert_can_preserve
                    && before == self.expected_changes
                    && native_insert_only_target(before, tx.total_changes(), tx.changes());
                self.expected_changes = tx.total_changes();
                if !preserve {
                    self.disable();
                }
            }
            None => {
                if tx.total_changes() != self.expected_changes {
                    self.disable();
                    self.expected_changes = tx.total_changes();
                }
            }
        }
    }
}

/// 单事务内跨 stage 复用公开闭包核验记忆的保存门控（#1875）。
/// 私有持有 `OwnedReadStmt` 与 `OwnedMainSchemaSentinel`（生命周期绑 `&'tx Transaction`），
/// 不依赖共享 `StatementCache` 或 `sqlite3_next_stmt` 扫描：
/// - `SQLITE_DBCONFIG_DEFENSIVE` 阻断 `PRAGMA main.schema_version` 覆写；
/// - 私有 `OwnedReadStmt::is_expired()` 捕获 `CREATE TEMP VIEW s_content_nodes` / 授权器变更 / DDL；
/// - 私有 `OwnedMainSchemaSentinel::is_unchanged()` 捕获同事务 `main` DDL（`ALTER TABLE RENAME` +
///   `CREATE VIEW/TABLE` / `DROP TABLE`）；
/// - `sqlite3_table_column_metadata(temp, s_content_nodes)` 捕获 `CREATE TEMP TABLE s_content_nodes`；
/// - `WritePreservationGate` 核验 `!is_autocommit()`、`SQLITE_FCNTL_DATA_VERSION`、
///   `native_insert_can_preserve` 与精确 `total_changes`。
/// 前置条件：调用方在门控有效期间不得发起同事务 `SAVEPOINT` + `ROLLBACK TO`
/// （生产 `prepared.rs` 在 `publication_material` 闭包内不发起 savepoint）。
#[cfg(feature = "s_incremental")]
pub(crate) struct StagePreservationGate<'tx> {
    _tx: std::marker::PhantomData<&'tx ()>,
    gate: WritePreservationGate,
    read_stmt: Option<OwnedReadStmt>,
    main_schema_sentinel: Option<OwnedMainSchemaSentinel>,
}

#[cfg(feature = "s_incremental")]
impl<'tx> StagePreservationGate<'tx> {
    pub(crate) fn probe(tx: &'tx Transaction<'_>) -> Self {
        let mut gate = WritePreservationGate::probe(tx);
        let db = unsafe { tx.handle() };
        if gate.enabled && gate.insert_can_preserve && sqlite_defensive_enabled(db) {
            let read_stmt = OwnedReadStmt::prepare(tx).ok();
            let main_schema_sentinel =
                OwnedMainSchemaSentinel::prepare(tx, MAIN_NODES_SCHEMA_SENTINEL_C);
            if read_stmt.is_some() && main_schema_sentinel.is_some() {
                return Self {
                    _tx: std::marker::PhantomData,
                    gate,
                    read_stmt,
                    main_schema_sentinel,
                };
            }
        }
        gate.disable();
        Self {
            _tx: std::marker::PhantomData,
            gate,
            read_stmt: None,
            main_schema_sentinel: None,
        }
    }

    pub(crate) fn disable(&mut self) {
        self.gate.disable();
        self.read_stmt = None;
        self.main_schema_sentinel = None;
    }

    pub(crate) fn verify_at_changes(
        &mut self,
        tx: &Transaction<'_>,
        expected_changes: u64,
    ) -> bool {
        if !self.gate.enabled
            || !self.gate.insert_can_preserve
            || tx.is_autocommit()
            || tx.total_changes() != expected_changes
        {
            self.disable();
            return false;
        }
        use rusqlite::ffi;
        let db = unsafe { tx.handle() };
        if !sqlite_defensive_enabled(db)
            || !self
                .read_stmt
                .as_ref()
                .is_some_and(|stmt| stmt.db_handle == db as usize)
        {
            self.disable();
            return false;
        }
        let shadowed = unsafe {
            ffi::sqlite3_table_column_metadata(
                db,
                c"temp".as_ptr(),
                c"s_content_nodes".as_ptr(),
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        } == ffi::SQLITE_OK;
        if shadowed {
            self.disable();
            return false;
        }
        self.gate.expected_changes = expected_changes;
        if !self.gate.check_owned(tx, self.read_stmt.as_ref()) {
            self.disable();
            return false;
        }
        if !self
            .main_schema_sentinel
            .as_ref()
            .is_some_and(OwnedMainSchemaSentinel::is_unchanged)
        {
            self.disable();
            return false;
        }
        true
    }
}

/// 独占事务的 Public 闭包跨候选 memo 存储边界：读路径与 `TxStore` 一致（不缓存原件帧），
/// 仅在 `WritePreservationGate` 证明历次 `put` 未改写既有节点时允许跨候选复用 `AuditPublicMemo`。
#[cfg(any(not(feature = "s_incremental"), test))]
pub(super) struct TxPublicMemoStore<'a, 'conn> {
    tx: &'a mut Transaction<'conn>,
    gate: WritePreservationGate,
}

#[cfg(any(not(feature = "s_incremental"), test))]
impl<'a, 'conn> TxPublicMemoStore<'a, 'conn> {
    pub(super) fn new(tx: &'a mut Transaction<'conn>) -> Result<Self, CodecError> {
        ensure_format(tx)?;
        let gate = WritePreservationGate::probe(tx);
        Ok(Self { tx, gate })
    }
}

#[cfg(any(not(feature = "s_incremental"), test))]
impl NodeSource for TxPublicMemoStore<'_, '_> {
    fn allow_verified_read_dedupe(&self) -> bool {
        self.gate.enabled
    }

    fn read_scoped(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<s_content::job::ScopedNodeRead, CodecError> {
        self.checked_read_scoped(digest)
            .map(s_content::job::ScopedNodeRead::from_checked)
    }

    fn checked_read_scoped(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<Option<s_content::job::ScopedFrame>, CodecError> {
        let res = read_checked_node_scoped(self.tx, digest, None);
        if res.is_err() {
            self.gate.disable();
        }
        res
    }

    fn read(&mut self, digest: &NodeDigest) -> Result<NodeRead, CodecError> {
        self.checked_read(digest).map(|frame| match frame {
            None => NodeRead::Missing,
            Some(frame) => {
                let (tag, body) = frame.into_parts();
                NodeRead::Found { tag, body }
            }
        })
    }

    fn checked_read(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<Option<s_content::job::CheckedFrame>, CodecError> {
        self.checked_read_scoped(digest).and_then(|frame| {
            frame
                .map(s_content::job::ScopedFrame::into_frame)
                .transpose()
        })
    }
}

#[cfg(any(not(feature = "s_incremental"), test))]
impl NodeSink for TxPublicMemoStore<'_, '_> {
    fn put(&mut self, digest: NodeDigest, tag: u8, body: &[u8]) -> Result<(), CodecError> {
        let tx = &*self.tx;
        let mut wrote_before: Option<u64> = None;
        let result = TxStore {
            tx,
            work: None,
            read_stmt: None,
            use_owned_stmt: false,
            #[cfg(all(test, feature = "s_incremental"))]
            stage: None,
        }
        .put_before_write(digest, tag, body, || {
            wrote_before = Some(tx.total_changes());
        });
        self.gate.note_put(self.tx, wrote_before, result.is_ok());
        result
    }
}

/// 仅经写保持门控的独占事务存储可跨 `put` 复用 `AuditPublicMemo`；其余存储默认冷核验。
pub(crate) trait PublicMemoNodeStore: NodeStore + Sized {
    fn verify_public_with_memo(
        &mut self,
        memo: &mut s_content::AuditPublicMemo,
        r: &s_content::ContentRef,
    ) -> Result<(), CodecError> {
        let _ = memo;
        s_content::verify_refview(self, r.into(), s_content::Mode::Public)
    }
}

impl PublicMemoNodeStore for TxStore<'_, '_> {}
#[cfg(feature = "s_incremental")]
impl PublicMemoNodeStore for TxMaterialStore<'_, '_> {
    fn verify_public_with_memo(
        &mut self,
        memo: &mut s_content::AuditPublicMemo,
        r: &s_content::ContentRef,
    ) -> Result<(), CodecError> {
        if !self.gate.enabled {
            memo.clear();
            return s_content::verify_refview(self, r.into(), s_content::Mode::Public);
        }
        if !memo.is_empty() && !self.gate_ok() {
            memo.clear();
            return s_content::verify_refview(self, r.into(), s_content::Mode::Public);
        }
        let res = memo.verify_public_refs(self, [r.into()]);
        if res.is_err() {
            memo.clear();
            self.clear_cache();
            self.gate.disable();
            return res;
        }
        if !memo.is_empty() && !self.gate_ok() {
            memo.clear();
            return s_content::verify_refview(self, r.into(), s_content::Mode::Public);
        }
        Ok(())
    }
}
#[cfg(feature = "s_incremental")]
impl PublicMemoNodeStore for NativeReadLease<'_, '_> {}

#[cfg(any(not(feature = "s_incremental"), test))]
impl PublicMemoNodeStore for TxPublicMemoStore<'_, '_> {
    fn verify_public_with_memo(
        &mut self,
        memo: &mut s_content::AuditPublicMemo,
        r: &s_content::ContentRef,
    ) -> Result<(), CodecError> {
        if !self.gate.enabled {
            memo.clear();
            return s_content::verify_refview(self, r.into(), s_content::Mode::Public);
        }
        if !memo.is_empty() && !self.gate.check(self.tx, true) {
            memo.clear();
            return s_content::verify_refview(self, r.into(), s_content::Mode::Public);
        }
        let res = memo.verify_public_refs(self, [r.into()]);
        if res.is_err() {
            memo.clear();
            self.gate.disable();
            return res;
        }
        if !memo.is_empty() && !self.gate.check(self.tx, true) {
            memo.clear();
            return s_content::verify_refview(self, r.into(), s_content::Mode::Public);
        }
        Ok(())
    }
}

/// #1890：一次核验的只读快照作用域。作用域内的代码只拿到它：[`SnapshotQuery`] 白名单里的
/// 固定文本只读 SELECT、既有的只读读取函数与本模块的节点读者；拿不到底层连接，因此无从
/// 写入、改 DDL/authorizer/limit、结束事务或另开 reader（编译负例
/// `issue1890_read_snapshot_refusal`）。已核原件表挂在这里，随作用域丢弃，不跨作用域。
pub(super) struct ReadSnapshot<'s> {
    tx: &'s Transaction<'s>,
    clean_immediate: Option<u64>,
    frames: std::cell::RefCell<SnapshotFrames>,
}

/// #1890：作用域内唯一能执行的 SQL 文本。字段私有，模块外只能取这里列出的常量，
/// 不能拼出别的语句；`CheckedStatement::prepare` 另核单条语句且 `sqlite3_stmt_readonly`。
#[derive(Clone, Copy)]
pub(super) struct SnapshotQuery {
    sql: &'static std::ffi::CStr,
}
impl SnapshotQuery {
    pub(super) const fn sql(self) -> &'static std::ffi::CStr {
        self.sql
    }
    pub(super) const META_VALUE: Self = Self {
        sql: c"SELECT value FROM meta WHERE key = ?1",
    };
    pub(super) const CATALOG_ALL: Self = Self {
        sql: c"SELECT catalog_id,impl_status,proof_status,run_status,evidence_json FROM catalog",
    };
    pub(super) const CATALOG_ROW: Self = Self {
        sql: c"SELECT impl_status,proof_status,run_status,evidence_json FROM catalog WHERE catalog_id=?1",
    };
    pub(super) const INPUT_MESSAGE: Self = Self {
        sql: c"SELECT canonical_envelope FROM s_input_messages WHERE source_namespace=?1 AND source_epoch=?2 AND message_id=?3",
    };
    pub(super) const CLOCK_COMMIT: Self = Self {
        sql: c"SELECT generation,semantic_ns FROM s_clock_events WHERE clock_event_id=?1 AND phase='commit' AND attempt_index=?2",
    };
    pub(super) const WRITER_EPOCHS: Self = Self {
        sql: c"SELECT from_epoch,to_epoch,generation_at_transition FROM writer_epoch_history ORDER BY ordinal",
    };
    pub(super) const PUBLICATION_ROWS: Self = Self {
        sql: c"SELECT p.generation,p.batch_id,p.manifest_root,p.snapshot_root,p.delta_root,d.session_id,d.catalog_revision,d.base_cut,d.next_cut,d.seq_range_json,d.index_frontier,d.input_frontier,d.catalog_run_status,d.catalog_evidence_json,d.delta_json FROM s_content_publications p JOIN structure_deltas d ON d.generation=p.generation ORDER BY p.generation",
    };
    pub(super) const PUBLICATION_MANIFESTS: Self = Self {
        sql: c"SELECT p.manifest_root FROM s_content_publications p JOIN structure_deltas d ON d.generation=p.generation ORDER BY p.generation",
    };
    pub(super) const PUBLICATION_PUBLIC_ROOTS: Self = Self {
        sql: c"SELECT p.snapshot_root,p.delta_root FROM s_content_publications p JOIN structure_deltas d ON d.generation=p.generation ORDER BY p.generation",
    };
    pub(super) const OBJECTS: Self = Self {
        sql: c"SELECT object_id,object_revision,kind,fact_key,window_start,window_mid,window_end,generated_root,internal_root,immutable_root,birth_wire_root,batch_id,first_known_generation,first_known_cut,published_generation,withdrawn_generation,withdrawal_reason,superseded_by FROM s_content_objects ORDER BY rowid",
    };
    pub(super) const WITNESSES: Self = Self {
        sql: c"SELECT witness_id,object_id,slot,generated_root,wire_root,published_generation,merged_index FROM s_content_witnesses ORDER BY rowid",
    };
    pub(super) const RELATIONS: Self = Self {
        sql: c"SELECT relation_id,subject,relation_type,object,generated_root,published_generation FROM s_content_relations ORDER BY rowid",
    };
    pub(super) const OBSERVATIONS: Self = Self {
        sql: c"SELECT observation_id,kind,window_start,batch_id,generated_root,birth_wire_root,published_generation FROM s_content_observations ORDER BY rowid",
    };
    pub(super) const OBJECT_BIRTHS: Self = Self {
        sql: c"SELECT object_id,object_revision,kind,batch_id,first_known_generation,first_known_cut,published_generation,withdrawn_generation,withdrawal_reason,superseded_by FROM s_content_objects",
    };
    pub(super) const OBSERVATION_BIRTHS: Self = Self {
        sql:
            c"SELECT observation_id,kind,batch_id,published_generation FROM s_content_observations",
    };
    #[cfg(test)]
    pub(super) const ALL: [Self; 15] = [
        Self::META_VALUE,
        Self::CATALOG_ALL,
        Self::CATALOG_ROW,
        Self::INPUT_MESSAGE,
        Self::CLOCK_COMMIT,
        Self::WRITER_EPOCHS,
        Self::PUBLICATION_ROWS,
        Self::PUBLICATION_MANIFESTS,
        Self::PUBLICATION_PUBLIC_ROOTS,
        Self::OBJECTS,
        Self::WITNESSES,
        Self::RELATIONS,
        Self::OBSERVATIONS,
        Self::OBJECT_BIRTHS,
        Self::OBSERVATION_BIRTHS,
    ];
}

impl<'s> ReadSnapshot<'s> {
    /// 构造后调用方不得再直接使用 `tx`：入口以同名遮蔽，其余处只作调用实参的临时量。
    pub(super) fn new(tx: &'s Transaction<'_>) -> Self {
        Self {
            tx,
            clean_immediate: None,
            frames: Default::default(),
        }
    }
    /// #1890/#1875：仅由刚开启 BEGIN IMMEDIATE 且尚未写入任何行的审计入口构造；
    /// 任何 DML（含 SAVEPOINT 内写后回滚）都会永久推进 `total_changes`，令缓存立即且永久失效；
    /// DDL / authorizer / temp 遮蔽仍由门 3/4 与 `sqlite3_expired` 拦截。
    pub(super) fn new_clean_immediate(tx: &'s Transaction<'_>, entry_changes: u64) -> Self {
        Self {
            tx,
            clean_immediate: Some(entry_changes),
            frames: Default::default(),
        }
    }
    /// 只执行白名单里的固定文本；CheckedStatement 另核单条、`sqlite3_stmt_readonly`。
    pub(super) fn prepare(
        &self,
        query: SnapshotQuery,
    ) -> rusqlite::Result<newchan_rust::sqlite_checked::CheckedStatement<'s>> {
        newchan_rust::sqlite_checked::CheckedStatement::prepare(self.tx, query.sql)
    }
    pub(super) fn is_readonly_main(&self) -> rusqlite::Result<bool> {
        self.tx.is_readonly(rusqlite::MAIN_DB)
    }
    /// 证明绑定：是否读同一事务（原 `std::ptr::eq(tx, ..)`）。
    pub(super) fn same(&self, other: &ReadSnapshot<'_>) -> bool {
        self.reads(other.tx)
    }
    pub(super) fn reads(&self, tx: &Transaction<'_>) -> bool {
        std::ptr::eq(self.tx, tx)
    }
    #[cfg(test)]
    pub(crate) fn cached_frame_count(&self) -> usize {
        self.frames.borrow().frames.len()
    }
    pub(super) fn preload_unmetered_raw_nodes(&self) {
        {
            let frames = self.frames.borrow();
            if !frames.raw_staging.index.is_empty() || !frames.frames.is_empty() {
                return;
            }
        }
        let Ok(read_stmt) = OwnedReadStmt::prepare(self.tx) else {
            return;
        };
        let main_schema_sentinel = if self.clean_immediate.is_some() {
            let Some(sentinel) =
                OwnedMainSchemaSentinel::prepare(self.tx, MAIN_NODES_SCHEMA_SENTINEL_C)
            else {
                return;
            };
            Some(sentinel)
        } else {
            None
        };
        // 严格确认 main.s_content_nodes 为唯一主键 WITHOUT ROWID 真表、无任何二级/覆盖索引且无 temp 表/视图遮蔽，
        // 避免无主键坏库或覆盖索引改变扫描与点查的首行顺序。
        if !native_insert_can_preserve(self.tx).unwrap_or(false) {
            return;
        }
        if let Some(entry_changes) = self.clean_immediate {
            if self.tx.total_changes() != entry_changes
                || !sqlite_defensive_enabled(unsafe { self.tx.handle() })
            {
                return;
            }
        } else if unsafe {
            rusqlite::ffi::sqlite3_txn_state(self.tx.handle(), c"main".as_ptr())
                == rusqlite::ffi::SQLITE_TXN_WRITE
        } {
            return;
        }
        let Ok(mut scan) = newchan_rust::sqlite_checked::CheckedStatement::prepare(
            self.tx,
            c"SELECT digest, tag, body FROM s_content_nodes",
        ) else {
            return;
        };
        const MAX_RAW_BYTES: usize = SNAPSHOT_FRAME_BYTES / 2;
        const MAX_RAW_SLAB_BYTES: usize = 48 << 20;
        const MAX_RAW_ENTRIES: usize = 262_144;
        let mut staging = RawNodeStaging::default();
        let mut scan_ok = true;
        loop {
            let mut row = match scan.next() {
                Ok(Some(row)) => row,
                Ok(None) => break,
                Err(_) => {
                    scan_ok = false;
                    break;
                }
            };
            let digest = {
                let Ok(digest_bytes) = row.blob(0) else {
                    continue;
                };
                if digest_bytes.len() != 32 {
                    continue;
                }
                let mut d = [0u8; 32];
                d.copy_from_slice(digest_bytes);
                d
            };
            // 无主键坏库中点查取首行；同摘要后续行绝不覆盖首行（无论首行合法或回退 SQL）。
            if staging.index.len() >= MAX_RAW_ENTRIES.min(SNAPSHOT_FRAME_ENTRIES) {
                if !staging.index.contains_key(&digest) {
                    break;
                }
                continue;
            }
            if staging.index.len() == staging.index.capacity() {
                if staging.index.contains_key(&digest) {
                    continue;
                }
                if staging.index.try_reserve(1).is_err()
                    || staging.allocated_bytes() > MAX_RAW_BYTES
                {
                    break;
                }
            }
            let hashbrown::hash_map::Entry::Vacant(slot) = staging.index.entry(digest) else {
                continue;
            };
            let valid_tag = row.integer(1).ok().and_then(|v| u8::try_from(v).ok());
            let valid_body = if valid_tag.is_some() {
                row.blob(2).ok()
            } else {
                None
            };
            let (Some(tag), Some(body)) = (valid_tag, valid_body) else {
                slot.insert(RawSlot::FallbackToSql);
                continue;
            };
            let Some(new_slab_len) = staging.slab.len().checked_add(body.len()) else {
                break;
            };
            if new_slab_len > MAX_RAW_SLAB_BYTES || new_slab_len > u32::MAX as usize {
                break;
            }
            if new_slab_len > staging.slab.capacity() {
                drop(slot);
                let target_cap = new_slab_len
                    .max(staging.slab.capacity().saturating_mul(2))
                    .min(MAX_RAW_SLAB_BYTES);
                if staging
                    .slab
                    .try_reserve_exact(target_cap - staging.slab.len())
                    .is_err()
                {
                    break;
                }
                if staging.allocated_bytes() > MAX_RAW_BYTES {
                    break;
                }
                let off = staging.slab.len() as u32;
                let len = body.len() as u32;
                staging.slab.extend_from_slice(body);
                staging.index.insert(
                    digest,
                    RawSlot::Valid {
                        tag,
                        off,
                        len,
                        verified: false,
                    },
                );
                staging.valid_count += 1;
                continue;
            }
            let off = staging.slab.len() as u32;
            let len = body.len() as u32;
            staging.slab.extend_from_slice(body);
            slot.insert(RawSlot::Valid {
                tag,
                off,
                len,
                verified: false,
            });
            staging.valid_count += 1;
        }
        if scan.finalize().is_err() || !scan_ok || staging.valid_count == 0 {
            return;
        }
        if staging.allocated_bytes() > MAX_RAW_BYTES {
            staging.slab.shrink_to_fit();
            staging.index.shrink_to_fit();
            if staging.allocated_bytes() > MAX_RAW_BYTES {
                return;
            }
        }
        if let Some(epoch) = snapshot_epoch_checked_raw(
            self.tx,
            self.clean_immediate,
            None,
            &read_stmt,
            main_schema_sentinel.as_ref(),
        ) {
            let mut frames = self.frames.borrow_mut();
            frames.install_cold(epoch, read_stmt, main_schema_sentinel);
            frames.raw_staging = staging;
        }
    }

    /// 本作用域的节点读者，共用本快照的已核原件表。
    pub(super) fn store(&self) -> Result<ReadStore<'_>, CodecError> {
        ensure_format(self.tx)?;
        Ok(ReadStore {
            conn: self.tx,
            same_material: None,
            clean_immediate: self.clean_immediate,
            frames: Some(&self.frames),
            batch_depth: 0,
        })
    }
    /// 以下只转发既有的只读读取函数，全部经这里。测试构建下断言被转发的读取既没写库
    /// （`total_changes` 不变），也没把事务升级到 READ 以上；将来有人在这些函数体里加写，
    /// 先挂的是单测，而不是只剩运行时门默默作废缓存、速度退回基线。
    fn forward<T>(&self, read: impl FnOnce(&'s Transaction<'s>) -> T) -> T {
        #[cfg(test)]
        let before = (self.tx.total_changes(), Self::txn_state(self.tx));
        let out = read(self.tx);
        #[cfg(test)]
        {
            assert_eq!(
                self.tx.total_changes(),
                before.0,
                "ReadSnapshot 转发的读取写了库"
            );
            let after = Self::txn_state(self.tx);
            assert!(
                after <= before.1.max(rusqlite::ffi::SQLITE_TXN_READ),
                "ReadSnapshot 转发的读取把事务升级到了 READ 以上：{} → {after}",
                before.1
            );
        }
        out
    }
    #[cfg(test)]
    fn txn_state(tx: &Transaction<'_>) -> i32 {
        // SAFETY：只读查询本连接所有库的事务状态，不改连接或语句状态。
        unsafe { rusqlite::ffi::sqlite3_txn_state(tx.handle(), std::ptr::null()) }
    }
    pub(super) fn verify_required_meta(&self) -> Result<i64, String> {
        self.forward(|tx| crate::verify_required_meta(tx))
    }
    pub(super) fn control_meta_text_admitted(
        &self,
        key: &str,
        owner: Option<&s_content::capture_allocation::OwnedBudget>,
        work: Option<&WorkScope>,
    ) -> Result<Option<crate::v3::business_json::TextValue>, String> {
        self.forward(|tx| crate::v2::control_meta_text_admitted(tx, key, owner, work))
    }
    pub(super) fn control_meta_i64(
        &self,
        key: &str,
        owner: Option<&s_content::capture_allocation::OwnedBudget>,
    ) -> Result<i64, String> {
        self.forward(|tx| crate::v2::control_meta_i64(tx, key, owner))
    }
    pub(super) fn layout(&self) -> Result<crate::v3::layout::Layout, String> {
        self.forward(|tx| crate::v3::layout::Layout::of_library(tx))
    }
    pub(super) fn publication_projection(
        &self,
        store: &crate::v3::audit_store::HashReader<'_>,
    ) -> Result<crate::content_publication::PublicationProjection<'s, 's>, String> {
        self.forward(|tx| crate::content_publication::PublicationProjection::new(tx, store))
    }
    pub(super) fn publication_projection_snapshot(
        &self,
        store: &crate::v3::audit_store::HashReader<'_>,
    ) -> Result<crate::content_publication::PublicationProjection<'s, 's>, String> {
        let clean_immediate = self.clean_immediate;
        self.forward(|tx| {
            crate::content_publication::PublicationProjection::new_for_snapshot(
                tx,
                store,
                clean_immediate,
            )
        })
    }
    pub(super) fn resolve_indexed_templates_pending_view(
        &self,
        store: &mut (impl crate::v3::audit_store::CodecStore + ?Sized),
        metadata: crate::content_manifest::MetadataView<'_>,
        roots: crate::content_manifest::RootsView<'_>,
        batch_id: &str,
        previous_frontier: i64,
    ) -> Result<crate::content_publication::PendingRefTemplates, String> {
        self.forward(|tx| {
            crate::content_publication::resolve_indexed_templates_pending_view(
                tx,
                store,
                metadata,
                roots,
                batch_id,
                previous_frontier,
            )
        })
    }
    pub(super) fn resolve_ordinary_indexed_templates_pending_view_verified(
        &self,
        store: &mut crate::v3::audit_store::HashReader<'_>,
        metadata: crate::content_manifest::MetadataView<'_>,
        roots: crate::content_manifest::RootsView<'_>,
        batch_id: &str,
        previous_frontier: i64,
        projection: &mut crate::content_publication::PublicationProjection<'_, '_>,
    ) -> Result<crate::content_publication::PendingRefTemplates, String> {
        self.forward(|tx| {
            crate::content_publication::resolve_ordinary_indexed_templates_pending_view_verified(
                tx,
                store,
                metadata,
                roots,
                batch_id,
                previous_frontier,
                projection,
            )
        })
    }
    pub(super) fn resolve_ordinary_indexed_templates_pending_view(
        &self,
        store: &mut crate::v3::audit_store::HashReader<'_>,
        metadata: crate::content_manifest::MetadataView<'_>,
        roots: crate::content_manifest::RootsView<'_>,
        batch_id: &str,
        previous_frontier: i64,
        projection: &mut crate::content_publication::PublicationProjection<'_, '_>,
    ) -> Result<crate::content_publication::PendingRefTemplates, String> {
        self.forward(|tx| {
            crate::content_publication::resolve_ordinary_indexed_templates_pending_view(
                tx,
                store,
                metadata,
                roots,
                batch_id,
                previous_frontier,
                projection,
            )
        })
    }
    pub(super) fn resolve_native_dual_templates_pending_view(
        &self,
        store: &mut crate::v3::audit_store::HashReader<'_>,
        metadata: crate::content_manifest::MetadataView<'_>,
        roots: crate::content_manifest::RootsView<'_>,
        batch: &str,
        previous: i64,
        projection: &crate::v3::object_index::NativeCutProjection<'_, '_, '_>,
    ) -> Result<crate::content_publication::PendingRefTemplates, String> {
        self.forward(|tx| {
            crate::content_publication::resolve_native_dual_templates_pending_view(
                tx, store, metadata, roots, batch, previous, projection,
            )
        })
    }
    #[cfg(test)]
    pub(super) fn trace_window(&self, boundary: &'static str, edge: &'static str, ok: bool) {
        let outcome = match (edge, ok) {
            ("begin", _) => "pending",
            (_, true) => "ok",
            _ => "error",
        };
        crate::v3::diagnostic_s4_read_trace::audit_window(self.tx, boundary, edge, outcome);
    }
    #[cfg(test)]
    pub(super) fn trace_begin(&self, boundary: &'static str) {
        crate::v3::diagnostic_s4_read_trace::begin(self.tx, boundary);
    }
    #[cfg(test)]
    pub(super) fn trace_end<T, E>(&self, boundary: &'static str, result: &Result<T, E>) {
        crate::v3::diagnostic_s4_read_trace::end(self.tx, boundary, result);
    }
}

/// 已核原件表：只收 F 核验通过的 Found；Missing、错误不入表。计入字节 = 正文长度 +
/// 每条目固定开销，入表前先按剩余额度筛选。
/// 表只在一个纪元内有效：纪元变化、或任一门不成立，整表作废。
/// `NodeDigest` 已是 32 字节 SHA-256 摘要，直接取前 8 字节作散列，避免热路径重复 SipHash。
#[derive(Default)]
struct DigestPrefixHasher(u64);
impl std::hash::Hasher for DigestPrefixHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        if bytes.len() >= 8 {
            self.0 = u64::from_ne_bytes(bytes[..8].try_into().unwrap());
        } else {
            let mut buf = [0u8; 8];
            buf[..bytes.len()].copy_from_slice(bytes);
            self.0 = u64::from_ne_bytes(buf);
        }
    }
}
type DigestBuildHasher = std::hash::BuildHasherDefault<DigestPrefixHasher>;

const SLICE_INLINE_MAX: usize = 96;

enum InlineBytes {
    Inline {
        buf: std::mem::MaybeUninit<[u8; SLICE_INLINE_MAX]>,
        len: u8,
    },
    Heap(Vec<u8>),
}
impl InlineBytes {
    #[inline]
    fn from_slice(bytes: &[u8]) -> Self {
        if bytes.len() <= SLICE_INLINE_MAX {
            let mut buf = std::mem::MaybeUninit::<[u8; SLICE_INLINE_MAX]>::uninit();
            // SAFETY: bytes.len() <= SLICE_INLINE_MAX，目标与源不重叠且已验证长度。
            unsafe {
                std::ptr::copy_nonoverlapping(
                    bytes.as_ptr(),
                    buf.as_mut_ptr().cast::<u8>(),
                    bytes.len(),
                );
            }
            Self::Inline {
                buf,
                len: bytes.len() as u8,
            }
        } else {
            Self::Heap(bytes.to_vec())
        }
    }
    #[inline]
    fn as_slice(&self) -> &[u8] {
        match self {
            Self::Inline { buf, len } => {
                // SAFETY: from_slice 已精确初始化前 *len 字节。
                unsafe { std::slice::from_raw_parts(buf.as_ptr().cast::<u8>(), *len as usize) }
            }
            Self::Heap(v) => v.as_slice(),
        }
    }
}

#[derive(Clone, Copy)]
enum RawSlot {
    Valid {
        tag: u8,
        off: u32,
        len: u32,
        verified: bool,
    },
    FallbackToSql,
}

#[derive(Default)]
struct RawNodeStaging {
    index: hashbrown::HashMap<NodeDigest, RawSlot, DigestBuildHasher>,
    slab: Vec<u8>,
    valid_count: usize,
}
impl RawNodeStaging {
    #[inline]
    fn allocated_bytes(&self) -> usize {
        self.slab
            .capacity()
            .saturating_add(self.index.allocation_size())
    }

    #[inline]
    fn get_valid(&self, digest: &NodeDigest) -> Option<(u8, u32, u32)> {
        match self.index.get(digest).copied() {
            Some(RawSlot::Valid { tag, off, len, .. }) => Some((tag, off, len)),
            _ => None,
        }
    }

    #[inline]
    fn remove_promoted(&mut self, digest: &NodeDigest) {
        if matches!(self.index.remove(digest), Some(RawSlot::Valid { .. })) {
            self.valid_count = self.valid_count.saturating_sub(1);
            if self.valid_count == 0 {
                *self = Self::default();
            }
        }
    }
}

#[derive(Default)]
struct SnapshotFrames {
    epoch: Option<SnapshotEpoch>,
    read_stmt: Option<OwnedReadStmt>,
    main_schema_sentinel: Option<OwnedMainSchemaSentinel>,
    frames: hashbrown::HashMap<NodeDigest, s_content::job::SharedCheckedFrame, DigestBuildHasher>,
    raw_staging: RawNodeStaging,
    frames_payload_bytes: usize,
}

fn snapshot_epoch_checked_raw(
    conn: &Connection,
    clean_immediate: Option<u64>,
    prev_epoch: Option<SnapshotEpoch>,
    stmt: &OwnedReadStmt,
    main_schema_sentinel: Option<&OwnedMainSchemaSentinel>,
) -> Option<SnapshotEpoch> {
    use rusqlite::ffi;
    let db = unsafe { conn.handle() };
    let total_changes = conn.total_changes();
    match clean_immediate {
        None => {
            if unsafe { ffi::sqlite3_txn_state(db, std::ptr::null()) } != ffi::SQLITE_TXN_READ
                || unsafe { ffi::sqlite3_txn_state(db, c"main".as_ptr()) } != ffi::SQLITE_TXN_READ
            {
                return None;
            }
        }
        Some(entry_changes) => {
            // 连接一旦初始化过 temp（例如前一次只读事务调用 PRAGMA temp.table_list），
            // 后续 BEGIN IMMEDIATE 会由 SQLite 自动把 main 与 temp 一并置为 SQLITE_TXN_WRITE；
            // 任意 main/temp DML 由 total_changes != entry_changes 拦截，temp DDL 与授权器变更由门 3 stmt.is_expired() 拦截，
            // 同事务 main DDL 由 SQLITE_DBCONFIG_DEFENSIVE（阻断 schema_version 覆写）+ main_schema_sentinel 拦截。
            if total_changes != entry_changes
                || unsafe { ffi::sqlite3_txn_state(db, c"main".as_ptr()) } != ffi::SQLITE_TXN_WRITE
                || !sqlite_defensive_enabled(db)
            {
                return None;
            }
        }
    }
    if stmt.is_expired() {
        return None;
    }
    if clean_immediate.is_some()
        && !main_schema_sentinel.is_some_and(OwnedMainSchemaSentinel::is_unchanged)
    {
        return None;
    }
    let mut version: u32 = 0;
    let rc = unsafe {
        ffi::sqlite3_file_control(
            db,
            std::ptr::null(),
            ffi::SQLITE_FCNTL_DATA_VERSION,
            (&mut version as *mut u32).cast(),
        )
    };
    if rc != ffi::SQLITE_OK {
        return None;
    }
    let epoch = [u64::from(version), total_changes];
    if prev_epoch != Some(epoch) {
        let shadowed = unsafe {
            ffi::sqlite3_table_column_metadata(
                db,
                c"temp".as_ptr(),
                c"s_content_nodes".as_ptr(),
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        } == ffi::SQLITE_OK;
        if shadowed {
            return None;
        }
        if clean_immediate.is_some() {
            let main_is_table = unsafe {
                ffi::sqlite3_table_column_metadata(
                    db,
                    c"main".as_ptr(),
                    c"s_content_nodes".as_ptr(),
                    std::ptr::null(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                )
            } == ffi::SQLITE_OK;
            if !main_is_table {
                return None;
            }
        }
    }
    Some(epoch)
}
/// (`SQLITE_FCNTL_DATA_VERSION` of main, `total_changes`)：任一连接提交、或本连接写过
/// 即推进；用来在第二道防线上识别「事务结束又重开」（ABA）。
type SnapshotEpoch = [u64; 2];
const SNAPSHOT_FRAME_BYTES: usize = 128 << 20;
const SNAPSHOT_FRAME_ENTRIES: usize = 1 << 20;

#[inline]
fn shared_frame_heap_bytes(body_len: usize) -> usize {
    let header = 2 * std::mem::size_of::<usize>();
    let align = std::mem::align_of::<usize>();
    header
        .saturating_add(body_len)
        .checked_next_multiple_of(align)
        .unwrap_or(usize::MAX)
}

impl SnapshotFrames {
    #[cfg(test)]
    #[inline]
    fn allocated_bytes(&self) -> usize {
        self.frames_payload_bytes
            .saturating_add(self.frames.allocation_size())
            .saturating_add(self.raw_staging.allocated_bytes())
    }

    #[inline]
    fn projected_peak_bytes_for_insert(&self, body_len: usize) -> usize {
        let payload = shared_frame_heap_bytes(body_len);
        let table_peak = if self.frames.len() < self.frames.capacity() {
            self.frames.allocation_size()
        } else {
            let entry = std::mem::size_of::<(NodeDigest, s_content::job::SharedCheckedFrame)>() + 1;
            let cur = self.frames.allocation_size();
            let next = cur.saturating_mul(2).max(16 * entry);
            // 扩容瞬间旧表与新表同时驻留，一并计入 128 MiB 上限。
            cur.saturating_add(next)
        };
        self.frames_payload_bytes
            .saturating_add(payload)
            .saturating_add(table_peak)
            .saturating_add(self.raw_staging.allocated_bytes())
    }

    #[inline]
    fn get_shared(&self, digest: &NodeDigest) -> Option<s_content::job::SharedCheckedFrame> {
        self.frames.get(digest).cloned()
    }

    fn keep(&mut self, digest: &NodeDigest, frame: &s_content::job::CheckedFrame) -> bool {
        let body_len = frame.body().len();
        if self.frames.len() >= SNAPSHOT_FRAME_ENTRIES
            || self.projected_peak_bytes_for_insert(body_len) > SNAPSHOT_FRAME_BYTES
            || self.frames.contains_key(digest)
            || frame.digest() != digest
        {
            return false;
        }
        // 入表只是尽力而为：内存预留或共享块分配失败就不缓存（下次照常真读），不中止进程。
        if self.frames.try_reserve(1).is_err() {
            return false;
        }
        let Some(shared) = frame.try_to_shared() else {
            return false;
        };
        self.frames.insert(*digest, shared);
        self.frames_payload_bytes = self
            .frames_payload_bytes
            .saturating_add(shared_frame_heap_bytes(body_len));
        true
    }

    fn keep_shared(
        &mut self,
        digest: &NodeDigest,
        shared: &s_content::job::SharedCheckedFrame,
    ) -> bool {
        let body_len = shared.body().len();
        if self.frames.len() >= SNAPSHOT_FRAME_ENTRIES
            || self.projected_peak_bytes_for_insert(body_len) > SNAPSHOT_FRAME_BYTES
            || self.frames.contains_key(digest)
            || shared.digest() != digest
            || self.frames.try_reserve(1).is_err()
        {
            return false;
        }
        self.frames.insert(*digest, shared.clone());
        self.frames_payload_bytes = self
            .frames_payload_bytes
            .saturating_add(shared_frame_heap_bytes(body_len));
        true
    }

    fn invalidate(&mut self) {
        if self.epoch.is_some()
            || self.read_stmt.is_some()
            || self.main_schema_sentinel.is_some()
            || !self.frames.is_empty()
            || !self.raw_staging.index.is_empty()
        {
            *self = Self::default();
        }
    }

    fn install_cold(
        &mut self,
        epoch: SnapshotEpoch,
        stmt: OwnedReadStmt,
        main_schema_sentinel: Option<OwnedMainSchemaSentinel>,
    ) {
        // 冷态安装必须整表复位，杜绝任何旧帧或旧字节账挂接到新纪元。
        *self = Self {
            epoch: Some(epoch),
            read_stmt: Some(stmt),
            main_schema_sentinel,
            ..Self::default()
        };
    }
}

pub(super) struct ReadStore<'a> {
    conn: &'a Connection,
    same_material: Option<SameMaterial>,
    clean_immediate: Option<u64>,
    /// 只有经 [`ReadSnapshot::store`] 取得的读者才有表；作用域外的读者每次真读。
    frames: Option<&'a std::cell::RefCell<SnapshotFrames>>,
    /// 单次无外部回调 `s_content` 只读遍历批内的嵌套深度；进入时已过完整四道门，
    /// 批内仅允许纯内存命中（`frames`/`raw_staging`），任一 SQL 未命中立即归零回退逐次核门。
    batch_depth: u32,
}

impl<'a> ReadStore<'a> {
    /// 整次闭包读取共用同一事务快照；调用者不得逐节点重新创建事务。
    pub(super) fn new(tx: &'a Transaction<'_>) -> Result<Self, CodecError> {
        ensure_format(tx)?;
        Ok(Self {
            conn: tx,
            same_material: None,
            clean_immediate: None,
            frames: None,
            batch_depth: 0,
        })
    }

    /// 仅由同事务 AuditMaterialSource 的 observed 路径调用：SnapshotFrames 非空时先查溢出表，
    /// 再按顺序执行 prepare + 单次 F；返回 `(frame, from_snapshot_frames)`。
    /// 仅 SQL 冷读且主池存不下时由调用方经 `keep_snapshot_frame` 溢出登记，避免双写与重复回填。
    pub(crate) fn checked_read_observed_with_frames(
        &mut self,
        digest: &NodeDigest,
        prepare: &mut dyn FnMut() -> Result<(), CodecError>,
    ) -> Result<Option<(s_content::job::CheckedFrame, bool)>, CodecError> {
        if let Some(cell) = self.frames {
            if !cell.borrow().frames.is_empty() {
                if let Some(frame) = self.frames().as_ref().and_then(|f| f.get_shared(digest)) {
                    let (tag, body) = (frame.tag(), frame.body().to_vec());
                    prepare()?;
                    return s_content::job::CheckedFrame::checked(digest, tag, body)
                        .map(|f| Some((f, true)));
                }
            }
            let mut frames = cell.borrow_mut();
            if frames.read_stmt.is_none() {
                frames.invalidate();
            }
            let res = OwnedReadStmt::query_or_reprepare(
                &mut frames.read_stmt,
                self.conn,
                digest,
                |tag, bytes| Ok((tag, bytes.to_vec())),
            );
            if res.is_err() && frames.read_stmt.is_none() {
                frames.invalidate();
            }
            drop(frames);
            let Some((tag, body)) = res? else {
                return Ok(None);
            };
            prepare()?;
            let frame = s_content::job::CheckedFrame::checked(digest, tag, body)?;
            return Ok(Some((frame, false)));
        }
        let Some((tag, body)) = read_material(self.conn, digest)? else {
            return Ok(None);
        };
        prepare()?;
        let frame = s_content::job::CheckedFrame::checked(digest, tag, body)?;
        Ok(Some((frame, false)))
    }

    pub(crate) fn checked_read_observed_scoped_with_frames(
        &mut self,
        digest: &NodeDigest,
        prepare: &mut dyn FnMut(bool) -> Result<(), CodecError>,
    ) -> Result<Option<(s_content::job::ScopedFrame, bool)>, CodecError> {
        if let Some(cell) = self.frames {
            let mut batch_checked_stmt = false;
            if self.batch_depth > 0 {
                let hit = {
                    let frames = cell.borrow();
                    if frames.read_stmt.is_some() {
                        batch_checked_stmt = true;
                        frames.frames.get(digest).cloned()
                    } else {
                        None
                    }
                };
                if let Some(frame) = hit {
                    prepare(true)?;
                    frame.recheck(digest)?;
                    return Ok(Some((
                        s_content::job::ScopedFrame::from_shared(frame, None),
                        true,
                    )));
                }
                self.batch_depth = 0;
            }
            if !batch_checked_stmt && !cell.borrow().frames.is_empty() {
                let hit = self.frames().as_ref().and_then(|f| f.get_shared(digest));
                if let Some(frame) = hit {
                    prepare(true)?;
                    frame.recheck(digest)?;
                    return Ok(Some((
                        s_content::job::ScopedFrame::from_shared(frame, None),
                        true,
                    )));
                }
            }
            let mut frames = cell.borrow_mut();
            if frames.read_stmt.is_none() {
                frames.invalidate();
            }
            let res = OwnedReadStmt::query_or_reprepare(
                &mut frames.read_stmt,
                self.conn,
                digest,
                |tag, bytes| Ok((tag, bytes.to_vec())),
            );
            if res.is_err() && frames.read_stmt.is_none() {
                frames.invalidate();
            }
            drop(frames);
            let Some((tag, body)) = res? else {
                return Ok(None);
            };
            prepare(false)?;
            let frame = s_content::job::CheckedFrame::checked(digest, tag, body)?;
            return Ok(Some((s_content::job::ScopedFrame::new(frame, None), false)));
        }
        let Some((tag, body)) = read_material(self.conn, digest)? else {
            return Ok(None);
        };
        prepare(false)?;
        let frame = s_content::job::CheckedFrame::checked(digest, tag, body)?;
        Ok(Some((s_content::job::ScopedFrame::new(frame, None), false)))
    }

    pub(crate) fn with_checked_read_observed_slice_with_frames(
        &mut self,
        digest: &NodeDigest,
        prepare: &mut dyn FnMut(bool) -> Result<(), CodecError>,
        pool_has_room: &dyn Fn(usize) -> bool,
        try_save_pool: &mut dyn FnMut(u8, &[u8]) -> bool,
        visit: &mut dyn FnMut(
            u8,
            &[u8],
            &s_content::job::CheckedNodeUsage,
        ) -> Result<(), CodecError>,
    ) -> Result<bool, CodecError> {
        if let Some(cell) = self.frames {
            let mut batch_checked_stmt = false;
            if self.batch_depth > 0 {
                let hit = {
                    let frames = cell.borrow();
                    if frames.read_stmt.is_some() {
                        batch_checked_stmt = true;
                        frames.frames.get(digest).cloned()
                    } else {
                        None
                    }
                };
                if let Some(frame) = hit {
                    prepare(true)?;
                    frame.recheck(digest)?;
                    visit(frame.tag(), frame.body(), frame.usage())?;
                    return Ok(true);
                }
                self.batch_depth = 0;
            }
            if !batch_checked_stmt && !cell.borrow().frames.is_empty() {
                let hit = self.frames().as_ref().and_then(|f| f.get_shared(digest));
                if let Some(frame) = hit {
                    prepare(true)?;
                    frame.recheck(digest)?;
                    visit(frame.tag(), frame.body(), frame.usage())?;
                    return Ok(true);
                }
            }
            let mut frames = cell.borrow_mut();
            if frames.read_stmt.is_none() {
                frames.invalidate();
            }
            let res = OwnedReadStmt::query_or_reprepare(
                &mut frames.read_stmt,
                self.conn,
                digest,
                |tag, bytes| Ok((tag, InlineBytes::from_slice(bytes))),
            );
            if res.is_err() && frames.read_stmt.is_none() {
                frames.invalidate();
            }
            drop(frames);
            let Some((tag, body_holder)) = res? else {
                return Ok(false);
            };
            let body = body_holder.as_slice();
            prepare(false)?;
            if pool_has_room(body.len()) {
                let usage = s_content::job::CheckedNodeUsage::checked(digest, tag, body)?;
                let _ = try_save_pool(tag, body);
                visit(tag, body, &usage)?;
                return Ok(true);
            }
            let read = s_content::job::SharedCheckedFrame::try_checked_or_owned(digest, tag, body)?;
            let saved = try_save_pool(tag, body);
            match read {
                Ok(shared) => {
                    if !saved {
                        if let Some(mut frames) = self.frames() {
                            frames.keep_shared(digest, &shared);
                        }
                    }
                    visit(shared.tag(), shared.body(), shared.usage())?;
                }
                Err(frame) => {
                    visit(frame.tag(), frame.body(), frame.usage())?;
                }
            }
            return Ok(true);
        }
        let Some((tag, body)) = read_material(self.conn, digest)? else {
            return Ok(false);
        };
        prepare(false)?;
        let usage = s_content::job::CheckedNodeUsage::checked(digest, tag, &body)?;
        let _ = try_save_pool(tag, &body);
        visit(tag, &body, &usage)?;
        Ok(true)
    }

    /// 仅由 AuditMaterialSource 在主原件池溢出时调用，按同快照纪元门溢出回填 SnapshotFrames。
    pub(crate) fn keep_snapshot_frame(
        &mut self,
        digest: &NodeDigest,
        frame: &s_content::job::CheckedFrame,
    ) {
        if let Some(mut frames) = self.frames() {
            frames.keep(digest, frame);
        }
    }

    pub(crate) fn keep_snapshot_scoped_frame(
        &mut self,
        digest: &NodeDigest,
        frame: &s_content::job::ScopedFrame,
    ) {
        if let Some(mut frames) = self.frames() {
            if frames.frames.len() < SNAPSHOT_FRAME_ENTRIES
                && frames.projected_peak_bytes_for_insert(frame.body().len())
                    <= SNAPSHOT_FRAME_BYTES
            {
                if let Some(shared) = s_content::job::SharedCheckedFrame::try_from_scoped(frame) {
                    frames.keep_shared(digest, &shared);
                }
            }
        }
    }

    /// 仅完整 audit 的无计费分支显式启用；局部素材随 reader 销毁。
    pub(super) fn enable_audit_same_material(&mut self) {
        self.same_material = Some(SameMaterial::default());
    }

    /// 第二道防线（#1890）：作用域内本无人能改连接，每次取表仍重核；任一门不成立或纪元
    /// 变化即整表作废，读取与基线一样走 SQL。
    fn frames(&self) -> Option<std::cell::RefMut<'a, SnapshotFrames>> {
        let mut frames = self.frames?.borrow_mut();
        let Some(stmt) = frames.read_stmt.as_ref() else {
            frames.invalidate();
            return None;
        };
        let checked =
            self.snapshot_epoch_checked(frames.epoch, stmt, frames.main_schema_sentinel.as_ref());
        match checked {
            Some(epoch) => {
                if frames.epoch != Some(epoch) {
                    frames.frames = hashbrown::HashMap::default();
                    frames.raw_staging = RawNodeStaging::default();
                    frames.frames_payload_bytes = 0;
                    frames.epoch = Some(epoch);
                }
                Some(frames)
            }
            None => {
                frames.invalidate();
                None
            }
        }
    }

    #[cfg(test)]
    fn snapshot_epoch(&self) -> Option<SnapshotEpoch> {
        let frames = self.frames?.borrow();
        let stmt = frames.read_stmt.as_ref()?;
        self.snapshot_epoch_checked(None, stmt, frames.main_schema_sentinel.as_ref())
    }

    /// 四道门全部成立时给出纪元，否则 None：
    /// 1. 普通只读事务：main 为 `SQLITE_TXN_READ` 且全库不超过 READ；
    ///    刚开启且未写入的 `BEGIN IMMEDIATE`（`clean_immediate = Some(entry_changes)`）：
    ///    main 为 `SQLITE_TXN_WRITE`、`total_changes == entry_changes` 且连接已启用
    ///    `SQLITE_DBCONFIG_DEFENSIVE`（阻止改写 `schema_version` cookie；已初始化的 temp 在
    ///    `BEGIN IMMEDIATE` 下同为 WRITE，temp/main 任意 DML 由 `total_changes` 拦截，temp DDL
    ///    与授权器变更由门 3 拦截，同事务 main DDL 由无行 `main_schema_sentinel` 拦截）；
    /// 2. temp 里没有遮蔽不带库名 `s_content_nodes` 的同名表（首次建立纪元或纪元变化时查，
    ///    `clean_immediate` 同时要求 `main.s_content_nodes` 为真表而非视图；后续任何 temp schema
    ///    变更都会令本连接全部语句过期并由门 3 立即挡住）；
    /// 3. 本快照私有的预编译 `READ_NODE_SQL` 语句未过期（O(1) `sqlite3_expired`）；
    /// 4. `SQLITE_FCNTL_DATA_VERSION` + `total_changes` 组成纪元防 ABA。
    ///
    /// 普通只读路径全部走 FFI，不执行 SQL，不调用授权器；`clean_immediate` 仅多一步无行
    /// `WHERE 0` 见证（稳态不扫表、不调用授权器）。
    fn snapshot_epoch_checked(
        &self,
        prev_epoch: Option<SnapshotEpoch>,
        stmt: &OwnedReadStmt,
        main_schema_sentinel: Option<&OwnedMainSchemaSentinel>,
    ) -> Option<SnapshotEpoch> {
        snapshot_epoch_checked_raw(
            self.conn,
            self.clean_immediate,
            prev_epoch,
            stmt,
            main_schema_sentinel,
        )
    }

    fn checked_read_sql(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<Option<s_content::job::CheckedFrame>, CodecError> {
        let Some(material) = self.same_material.as_mut() else {
            return read_checked_node(self.conn, digest);
        };
        match read_material(self.conn, digest)? {
            None => Ok(None),
            Some((tag, body)) => material.check(digest, tag, body).map(Some),
        }
    }
}

/// 作用域内同一摘要第二次读取交出第一次 F 核验通过的原件，不再发 SQL，但每次重新执行 F
/// （命中不等于 F 成功）；未命中照旧真读，核验读成功后入表。
impl NodeSource for ReadStore<'_> {
    fn allow_verified_read_dedupe(&self) -> bool {
        self.frames.is_some()
    }

    fn enter_read_batch(&mut self) -> bool {
        if self.batch_depth > 0 {
            if let Some(next) = self.batch_depth.checked_add(1) {
                self.batch_depth = next;
                return true;
            }
            return false;
        }
        if self.frames().is_some() {
            self.batch_depth = 1;
            true
        } else {
            false
        }
    }

    fn leave_read_batch(&mut self) {
        self.batch_depth = self.batch_depth.saturating_sub(1);
    }

    fn with_checked_read_slice(
        &mut self,
        digest: &NodeDigest,
        visit: &mut dyn FnMut(u8, &[u8]) -> Result<(), CodecError>,
    ) -> Result<bool, CodecError> {
        let same_material = self.same_material.is_some();
        if let Some(cell) = self.frames {
            let mut inline_buf = std::mem::MaybeUninit::<[u8; SLICE_INLINE_MAX]>::uninit();
            enum CacheHit {
                Inline { tag: u8, len: usize },
                Shared(s_content::job::SharedCheckedFrame),
                Owned(s_content::job::CheckedFrame),
                LargeVerified { tag: u8, body: Vec<u8> },
            }
            #[inline]
            fn lookup_in_frames(
                frames: &mut SnapshotFrames,
                digest: &NodeDigest,
                same_material: bool,
                inline_buf: &mut std::mem::MaybeUninit<[u8; SLICE_INLINE_MAX]>,
            ) -> Result<Option<CacheHit>, CodecError> {
                if !frames.raw_staging.index.is_empty() {
                    if let Some(RawSlot::Valid {
                        tag,
                        off,
                        len,
                        verified,
                    }) = frames.raw_staging.index.get_mut(digest)
                    {
                        let (tag, off_u, len_u) = (*tag, *off as usize, *len as usize);
                        let bytes = &frames.raw_staging.slab[off_u..off_u + len_u];
                        if len_u <= SLICE_INLINE_MAX {
                            if !same_material || !*verified {
                                s_content::job::CheckedNodeUsage::checked(digest, tag, bytes)?;
                                *verified = true;
                            }
                            // SAFETY: len_u <= SLICE_INLINE_MAX，目标与源不重叠。
                            unsafe {
                                std::ptr::copy_nonoverlapping(
                                    bytes.as_ptr(),
                                    inline_buf.as_mut_ptr().cast::<u8>(),
                                    len_u,
                                );
                            }
                            return Ok(Some(CacheHit::Inline { tag, len: len_u }));
                        }
                        if !same_material || !*verified {
                            let read = s_content::job::SharedCheckedFrame::try_checked_or_owned(
                                digest, tag, bytes,
                            )?;
                            return match read {
                                Ok(shared) => {
                                    if frames.keep_shared(digest, &shared) {
                                        frames.raw_staging.remove_promoted(digest);
                                    } else {
                                        if let Some(RawSlot::Valid { verified, .. }) =
                                            frames.raw_staging.index.get_mut(digest)
                                        {
                                            *verified = true;
                                        }
                                    }
                                    Ok(Some(CacheHit::Shared(shared)))
                                }
                                Err(frame) => Ok(Some(CacheHit::Owned(frame))),
                            };
                        }
                        return Ok(Some(CacheHit::LargeVerified {
                            tag,
                            body: bytes.to_vec(),
                        }));
                    }
                }
                if !frames.frames.is_empty() {
                    if let Some(frame) = frames.frames.get(digest) {
                        if !same_material {
                            frame.recheck(digest)?;
                        }
                        return Ok(Some(CacheHit::Shared(frame.clone())));
                    }
                }
                Ok(None)
            }
            let mut batch_checked_maps = false;
            if self.batch_depth > 0 {
                let mut frames = cell.borrow_mut();
                let hit = if frames.read_stmt.is_some() {
                    batch_checked_maps = true;
                    lookup_in_frames(&mut frames, digest, same_material, &mut inline_buf)?
                } else {
                    None
                };
                drop(frames);
                if let Some(hit) = hit {
                    match hit {
                        CacheHit::Inline { tag, len } => {
                            // SAFETY: lookup_in_frames 已初始化前 len 字节。
                            let slice = unsafe {
                                std::slice::from_raw_parts(inline_buf.as_ptr().cast::<u8>(), len)
                            };
                            visit(tag, slice)?;
                        }
                        CacheHit::Shared(shared) => visit(shared.tag(), shared.body())?,
                        CacheHit::Owned(frame) => visit(frame.tag(), frame.body())?,
                        CacheHit::LargeVerified { tag, body } => visit(tag, &body)?,
                    }
                    return Ok(true);
                }
                self.batch_depth = 0;
            }
            if let Some(mut frames) = self.frames() {
                if !batch_checked_maps {
                    let hit =
                        lookup_in_frames(&mut frames, digest, same_material, &mut inline_buf)?;
                    if let Some(hit) = hit {
                        drop(frames);
                        match hit {
                            CacheHit::Inline { tag, len } => {
                                // SAFETY: lookup_in_frames 已初始化前 len 字节。
                                let slice = unsafe {
                                    std::slice::from_raw_parts(
                                        inline_buf.as_ptr().cast::<u8>(),
                                        len,
                                    )
                                };
                                visit(tag, slice)?;
                            }
                            CacheHit::Shared(shared) => visit(shared.tag(), shared.body())?,
                            CacheHit::Owned(frame) => visit(frame.tag(), frame.body())?,
                            CacheHit::LargeVerified { tag, body } => visit(tag, &body)?,
                        }
                        return Ok(true);
                    }
                }
                if frames.frames.len() < SNAPSHOT_FRAME_ENTRIES
                    && frames.projected_peak_bytes_for_insert(SAME_MATERIAL_BYTES)
                        <= SNAPSHOT_FRAME_BYTES
                {
                    let res = OwnedReadStmt::query_or_reprepare(
                        &mut frames.read_stmt,
                        self.conn,
                        digest,
                        |tag, bytes| {
                            s_content::job::SharedCheckedFrame::try_checked_or_owned(
                                digest, tag, bytes,
                            )
                        },
                    );
                    let Some(read) = (match res {
                        Ok(read) => read,
                        Err(e) => {
                            if frames.read_stmt.is_none() {
                                frames.invalidate();
                            }
                            return Err(e);
                        }
                    }) else {
                        return Ok(false);
                    };
                    match read {
                        Ok(shared) => {
                            if frames.read_stmt.as_ref().is_some_and(|s| {
                                self.snapshot_epoch_checked(
                                    frames.epoch,
                                    s,
                                    frames.main_schema_sentinel.as_ref(),
                                )
                                .is_some()
                            }) {
                                frames.keep_shared(digest, &shared);
                            }
                            drop(frames);
                            visit(shared.tag(), shared.body())?;
                        }
                        Err(frame) => {
                            drop(frames);
                            visit(frame.tag(), frame.body())?;
                        }
                    }
                    return Ok(true);
                }
                drop(frames);
                return match self.checked_read_sql(digest)? {
                    None => Ok(false),
                    Some(frame) => {
                        visit(frame.tag(), frame.body())?;
                        Ok(true)
                    }
                };
            }
        }
        match self.checked_read_scoped(digest)? {
            None => Ok(false),
            Some(frame) => {
                visit(frame.tag(), frame.body())?;
                Ok(true)
            }
        }
    }

    fn checked_read_observed(
        &mut self,
        digest: &NodeDigest,
        prepare: &mut dyn FnMut() -> Result<(), CodecError>,
    ) -> Result<Option<s_content::job::CheckedFrame>, CodecError> {
        self.checked_read_observed_with_frames(digest, prepare)
            .map(|got| got.map(|(frame, _)| frame))
    }

    fn checked_read_observed_scoped_hint(
        &mut self,
        digest: &NodeDigest,
        prepare: &mut dyn FnMut(bool) -> Result<(), CodecError>,
    ) -> Result<Option<s_content::job::ScopedFrame>, CodecError> {
        self.checked_read_observed_scoped_with_frames(digest, prepare)
            .map(|got| got.map(|(frame, _)| frame))
    }

    fn with_checked_read_observed_slice(
        &mut self,
        digest: &NodeDigest,
        prepare: &mut dyn FnMut(bool) -> Result<(), CodecError>,
        visit: &mut dyn FnMut(
            u8,
            &[u8],
            &s_content::job::CheckedNodeUsage,
        ) -> Result<(), CodecError>,
    ) -> Result<bool, CodecError> {
        self.with_checked_read_observed_slice_with_frames(
            digest,
            prepare,
            &|_| true,
            &mut |_, _| true,
            visit,
        )
    }

    fn read(&mut self, digest: &NodeDigest) -> Result<NodeRead, CodecError> {
        if self.batch_depth > 0 {
            if let Some(cell) = self.frames {
                let mut frames = cell.borrow_mut();
                if frames.read_stmt.is_some() {
                    if let Some(frame) = frames.get_shared(digest) {
                        let (tag, body) = s_content::job::CheckedFrame::checked(
                            digest,
                            frame.tag(),
                            frame.body().to_vec(),
                        )?
                        .into_parts();
                        return Ok(NodeRead::Found { tag, body });
                    }
                    if let Some((tag, off, len)) = frames.raw_staging.get_valid(digest) {
                        let bytes = &frames.raw_staging.slab[off as usize..(off + len) as usize];
                        let frame =
                            s_content::job::CheckedFrame::checked(digest, tag, bytes.to_vec())?;
                        if frames.keep(digest, &frame) {
                            frames.raw_staging.remove_promoted(digest);
                        }
                        let (tag, body) = frame.into_parts();
                        return Ok(NodeRead::Found { tag, body });
                    }
                }
                drop(frames);
            }
            self.batch_depth = 0;
        }
        if let Some(mut frames) = self.frames() {
            if let Some(frame) = frames.get_shared(digest) {
                let (tag, body) = s_content::job::CheckedFrame::checked(
                    digest,
                    frame.tag(),
                    frame.body().to_vec(),
                )?
                .into_parts();
                return Ok(NodeRead::Found { tag, body });
            }
            if let Some((tag, off, len)) = frames.raw_staging.get_valid(digest) {
                let bytes = &frames.raw_staging.slab[off as usize..(off + len) as usize];
                let frame = s_content::job::CheckedFrame::checked(digest, tag, bytes.to_vec())?;
                if frames.keep(digest, &frame) {
                    frames.raw_staging.remove_promoted(digest);
                }
                let (tag, body) = frame.into_parts();
                return Ok(NodeRead::Found { tag, body });
            }
        }
        read_node(self.conn, digest)
    }

    fn checked_read(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<Option<s_content::job::CheckedFrame>, CodecError> {
        if let Some(cell) = self.frames {
            if self.batch_depth > 0 {
                let mut frames = cell.borrow_mut();
                if frames.read_stmt.is_some() {
                    if let Some(frame) = frames.get_shared(digest) {
                        return if self.same_material.is_some() {
                            if frame.digest() == digest {
                                Ok(frame.to_checked_frame())
                            } else {
                                frame.checked_same_material(
                                    digest,
                                    frame.tag(),
                                    frame.body().to_vec(),
                                )
                            }
                        } else {
                            s_content::job::CheckedFrame::checked(
                                digest,
                                frame.tag(),
                                frame.body().to_vec(),
                            )
                        }
                        .map(Some);
                    }
                    if let Some((tag, off, len)) = frames.raw_staging.get_valid(digest) {
                        let bytes = &frames.raw_staging.slab[off as usize..(off + len) as usize];
                        let frame =
                            s_content::job::CheckedFrame::checked(digest, tag, bytes.to_vec())?;
                        if frames.keep(digest, &frame) {
                            frames.raw_staging.remove_promoted(digest);
                        }
                        return Ok(Some(frame));
                    }
                }
                drop(frames);
                self.batch_depth = 0;
            }
            if let Some(mut frames) = self.frames() {
                if let Some(frame) = frames.get_shared(digest) {
                    return if self.same_material.is_some() {
                        if frame.digest() == digest {
                            Ok(frame.to_checked_frame())
                        } else {
                            frame.checked_same_material(digest, frame.tag(), frame.body().to_vec())
                        }
                    } else {
                        s_content::job::CheckedFrame::checked(
                            digest,
                            frame.tag(),
                            frame.body().to_vec(),
                        )
                    }
                    .map(Some);
                }
                if let Some((tag, off, len)) = frames.raw_staging.get_valid(digest) {
                    let bytes = &frames.raw_staging.slab[off as usize..(off + len) as usize];
                    let frame = s_content::job::CheckedFrame::checked(digest, tag, bytes.to_vec())?;
                    if frames.keep(digest, &frame) {
                        frames.raw_staging.remove_promoted(digest);
                    }
                    return Ok(Some(frame));
                }
                let has_room = frames.frames.len() < SNAPSHOT_FRAME_ENTRIES
                    && frames.projected_peak_bytes_for_insert(SAME_MATERIAL_BYTES)
                        <= SNAPSHOT_FRAME_BYTES;
                if has_room {
                    let res = OwnedReadStmt::query_or_reprepare(
                        &mut frames.read_stmt,
                        self.conn,
                        digest,
                        |tag, bytes| {
                            s_content::job::CheckedFrame::checked(digest, tag, bytes.to_vec())
                        },
                    );
                    let frame = match res {
                        Ok(frame) => frame,
                        Err(e) => {
                            if frames.read_stmt.is_none() {
                                frames.invalidate();
                            }
                            return Err(e);
                        }
                    };
                    if let Some(ref f) = frame {
                        if frames.read_stmt.as_ref().is_some_and(|s| {
                            self.snapshot_epoch_checked(
                                frames.epoch,
                                s,
                                frames.main_schema_sentinel.as_ref(),
                            )
                            .is_some()
                        }) {
                            frames.keep(digest, f);
                        }
                    }
                    return Ok(frame);
                }
                drop(frames);
                let frame = self.checked_read_sql(digest)?;
                if let (Some(ref f), Some(mut frames)) = (&frame, self.frames()) {
                    frames.keep(digest, f);
                }
                return Ok(frame);
            }
            // 冷态或刚失效：先编译并执行私有语句，再按四道门决定是否保留语句与入表。
            #[cfg(test)]
            SQL_READS.with(|calls| calls.set(calls.get() + 1));
            let mut stmt = OwnedReadStmt::prepare(self.conn)?;
            let main_schema_sentinel = self.clean_immediate.and_then(|_| {
                OwnedMainSchemaSentinel::prepare(self.conn, MAIN_NODES_SCHEMA_SENTINEL_C)
            });
            let frame = if let Some(material) = self.same_material.as_mut() {
                match stmt.query_row_uncounted(self.conn, digest, |tag, bytes| {
                    Ok((tag, bytes.to_vec()))
                })? {
                    None => None,
                    Some((tag, body)) => Some(material.check(digest, tag, body)?),
                }
            } else {
                stmt.query_row_uncounted(self.conn, digest, |tag, bytes| {
                    s_content::job::CheckedFrame::checked(digest, tag, bytes.to_vec())
                })?
            };
            if let Some(epoch) =
                self.snapshot_epoch_checked(None, &stmt, main_schema_sentinel.as_ref())
            {
                let mut frames = cell.borrow_mut();
                frames.install_cold(epoch, stmt, main_schema_sentinel);
                if let Some(ref f) = frame {
                    frames.keep(digest, f);
                }
            }
            return Ok(frame);
        }
        self.checked_read_sql(digest)
    }

    fn checked_read_scoped(
        &mut self,
        digest: &NodeDigest,
    ) -> Result<Option<s_content::job::ScopedFrame>, CodecError> {
        if let Some(cell) = self.frames {
            if self.batch_depth > 0 {
                let mut frames = cell.borrow_mut();
                if frames.read_stmt.is_some() {
                    if let Some(frame) = frames.frames.get(digest) {
                        return if self.same_material.is_some() {
                            Ok(Some(s_content::job::ScopedFrame::from_shared(
                                frame.clone(),
                                None,
                            )))
                        } else {
                            frame.recheck(digest)?;
                            Ok(Some(s_content::job::ScopedFrame::from_shared(
                                frame.clone(),
                                None,
                            )))
                        };
                    }
                    if let Some((tag, off, len)) = frames.raw_staging.get_valid(digest) {
                        let bytes = &frames.raw_staging.slab[off as usize..(off + len) as usize];
                        let read = s_content::job::SharedCheckedFrame::try_checked_or_owned(
                            digest, tag, bytes,
                        )?;
                        return match read {
                            Ok(shared) => {
                                if frames.keep_shared(digest, &shared) {
                                    frames.raw_staging.remove_promoted(digest);
                                }
                                Ok(Some(s_content::job::ScopedFrame::from_shared(shared, None)))
                            }
                            Err(frame) => Ok(Some(s_content::job::ScopedFrame::new(frame, None))),
                        };
                    }
                }
                drop(frames);
                self.batch_depth = 0;
            }
            if let Some(mut frames) = self.frames() {
                if let Some(frame) = frames.frames.get(digest) {
                    return if self.same_material.is_some() {
                        Ok(Some(s_content::job::ScopedFrame::from_shared(
                            frame.clone(),
                            None,
                        )))
                    } else {
                        frame.recheck(digest)?;
                        Ok(Some(s_content::job::ScopedFrame::from_shared(
                            frame.clone(),
                            None,
                        )))
                    };
                }
                if let Some((tag, off, len)) = frames.raw_staging.get_valid(digest) {
                    let bytes = &frames.raw_staging.slab[off as usize..(off + len) as usize];
                    let read = s_content::job::SharedCheckedFrame::try_checked_or_owned(
                        digest, tag, bytes,
                    )?;
                    return match read {
                        Ok(shared) => {
                            if frames.keep_shared(digest, &shared) {
                                frames.raw_staging.remove_promoted(digest);
                            }
                            Ok(Some(s_content::job::ScopedFrame::from_shared(shared, None)))
                        }
                        Err(frame) => Ok(Some(s_content::job::ScopedFrame::new(frame, None))),
                    };
                }
                if frames.frames.len() < SNAPSHOT_FRAME_ENTRIES
                    && frames.projected_peak_bytes_for_insert(SAME_MATERIAL_BYTES)
                        <= SNAPSHOT_FRAME_BYTES
                {
                    let res = OwnedReadStmt::query_or_reprepare(
                        &mut frames.read_stmt,
                        self.conn,
                        digest,
                        |tag, bytes| {
                            s_content::job::SharedCheckedFrame::try_checked_or_owned(
                                digest, tag, bytes,
                            )
                        },
                    );
                    let Some(read) = (match res {
                        Ok(read) => read,
                        Err(e) => {
                            if frames.read_stmt.is_none() {
                                frames.invalidate();
                            }
                            return Err(e);
                        }
                    }) else {
                        return Ok(None);
                    };
                    return match read {
                        Ok(shared) => {
                            if frames.read_stmt.as_ref().is_some_and(|s| {
                                self.snapshot_epoch_checked(
                                    frames.epoch,
                                    s,
                                    frames.main_schema_sentinel.as_ref(),
                                )
                                .is_some()
                            }) {
                                frames.keep_shared(digest, &shared);
                            }
                            Ok(Some(s_content::job::ScopedFrame::from_shared(shared, None)))
                        }
                        Err(frame) => Ok(Some(s_content::job::ScopedFrame::new(frame, None))),
                    };
                }
                drop(frames);
                let Some(frame) = self.checked_read_sql(digest)? else {
                    return Ok(None);
                };
                return Ok(Some(s_content::job::ScopedFrame::new(frame, None)));
            }
            // 冷态或刚失效：单次编译执行私有语句；四道门成立即缓存语句与共享帧，免除二次门检与额外拷贝。
            #[cfg(test)]
            SQL_READS.with(|calls| calls.set(calls.get() + 1));
            let mut stmt = OwnedReadStmt::prepare(self.conn)?;
            let main_schema_sentinel = self.clean_immediate.and_then(|_| {
                OwnedMainSchemaSentinel::prepare(self.conn, MAIN_NODES_SCHEMA_SENTINEL_C)
            });
            if self.same_material.is_some() {
                let material = self.same_material.as_mut().unwrap();
                let Some((tag, body)) =
                    stmt.query_row_uncounted(self.conn, digest, |tag, bytes| {
                        Ok((tag, bytes.to_vec()))
                    })?
                else {
                    if let Some(epoch) =
                        self.snapshot_epoch_checked(None, &stmt, main_schema_sentinel.as_ref())
                    {
                        cell.borrow_mut()
                            .install_cold(epoch, stmt, main_schema_sentinel);
                    }
                    return Ok(None);
                };
                let frame = material.check(digest, tag, body)?;
                if let Some(epoch) =
                    self.snapshot_epoch_checked(None, &stmt, main_schema_sentinel.as_ref())
                {
                    let mut frames = cell.borrow_mut();
                    frames.install_cold(epoch, stmt, main_schema_sentinel);
                    frames.keep(digest, &frame);
                }
                return Ok(Some(s_content::job::ScopedFrame::new(frame, None)));
            }
            let Some(read) = stmt.query_row_uncounted(self.conn, digest, |tag, bytes| {
                s_content::job::SharedCheckedFrame::try_checked_or_owned(digest, tag, bytes)
            })?
            else {
                if let Some(epoch) =
                    self.snapshot_epoch_checked(None, &stmt, main_schema_sentinel.as_ref())
                {
                    cell.borrow_mut()
                        .install_cold(epoch, stmt, main_schema_sentinel);
                }
                return Ok(None);
            };
            return match read {
                Ok(shared) => {
                    if let Some(epoch) =
                        self.snapshot_epoch_checked(None, &stmt, main_schema_sentinel.as_ref())
                    {
                        let mut frames = cell.borrow_mut();
                        frames.install_cold(epoch, stmt, main_schema_sentinel);
                        frames.keep_shared(digest, &shared);
                    }
                    Ok(Some(s_content::job::ScopedFrame::from_shared(shared, None)))
                }
                Err(frame) => {
                    if let Some(epoch) =
                        self.snapshot_epoch_checked(None, &stmt, main_schema_sentinel.as_ref())
                    {
                        cell.borrow_mut()
                            .install_cold(epoch, stmt, main_schema_sentinel);
                    }
                    Ok(Some(s_content::job::ScopedFrame::new(frame, None)))
                }
            };
        }
        let Some(frame) = self.checked_read_sql(digest)? else {
            return Ok(None);
        };
        Ok(Some(s_content::job::ScopedFrame::new(frame, None)))
    }
}

#[cfg(all(test, not(feature = "s_lock_subset_testonly")))]
#[cfg(not(feature = "s_native_delta_part_a_testonly"))]
mod tests {
    use super::*;

    fn enabled<'a>(tx: &'a Transaction<'_>) -> ReadStore<'a> {
        let mut reader = ReadStore::new(tx).unwrap();
        reader.enable_audit_same_material();
        reader
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn same_material_reads_sql_twice_hashes_once_and_owns_current_bytes() {
        let mut conn = database("s-session/3");
        let tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let body = vec![1, 2, 3];
        let digest = s_content::frame(s_content::tag::BYTES_CHUNK, &body);
        TxStore::new(&tx)
            .unwrap()
            .put(digest, s_content::tag::BYTES_CHUNK, &body)
            .unwrap();
        let mut reader = enabled(&tx);
        let sql_before = SQL_READS.with(std::cell::Cell::get);
        let f_before = s_content::frame_calls_on_thread();
        let first = reader.checked_read(&digest).unwrap().unwrap();
        let usage = *first.usage();
        let (_, mut returned) = first.into_parts();
        returned[0] = 255;
        let second = reader.checked_read(&digest).unwrap().unwrap();
        assert_eq!(second.body(), body);
        assert_eq!(second.usage(), &usage);
        assert_eq!(SQL_READS.with(std::cell::Cell::get) - sql_before, 2);
        assert_eq!(s_content::frame_calls_on_thread() - f_before, 1);
        let mut other = enabled(&tx);
        let before = s_content::frame_calls_on_thread();
        assert!(other.checked_read(&digest).unwrap().is_some());
        assert_eq!(s_content::frame_calls_on_thread() - before, 1);
        let before = s_content::frame_calls_on_thread();
        assert!(matches!(
            reader.read(&digest).unwrap(),
            NodeRead::Found { .. }
        ));
        assert_eq!(
            s_content::frame_calls_on_thread() - before,
            1,
            "read保留原F路径"
        );
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn same_material_actual_transaction_changes_recheck_and_remove_stale_proof() {
        let mut conn = database("s-session/3");
        let tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let digest = s_content::frame(s_content::tag::BYTES_CHUNK, &[7]);
        TxStore::new(&tx)
            .unwrap()
            .put(digest, s_content::tag::BYTES_CHUNK, &[7])
            .unwrap();
        let mut reader = enabled(&tx);
        assert!(reader.checked_read(&digest).unwrap().is_some());
        assert_eq!(reader.same_material.as_ref().unwrap().retained_capacity, 1);
        tx.execute(
            "UPDATE s_content_nodes SET body=x'08' WHERE digest=?1",
            params![&digest[..]],
        )
        .unwrap();
        let before = s_content::frame_calls_on_thread();
        assert_eq!(
            reader.checked_read(&digest).unwrap_err().code(),
            code::NODE_DIGEST
        );
        assert_eq!(s_content::frame_calls_on_thread() - before, 1);
        assert!(reader.same_material.as_ref().unwrap().frames.is_empty());
        assert_eq!(reader.same_material.as_ref().unwrap().retained_capacity, 0);
        tx.execute(
            "UPDATE s_content_nodes SET body=x'07' WHERE digest=?1",
            params![&digest[..]],
        )
        .unwrap();
        assert!(reader.checked_read(&digest).unwrap().is_some());
        tx.execute(
            "UPDATE s_content_nodes SET tag=0 WHERE digest=?1",
            params![&digest[..]],
        )
        .unwrap();
        assert_eq!(
            reader.checked_read(&digest).unwrap_err().code(),
            code::NODE_DIGEST
        );
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn same_material_current_missing_sql_error_and_tag_error_never_fall_back() {
        let mut conn = database("s-session/3");
        let tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let digest = s_content::frame(s_content::tag::BOOL_TRUE, &[]);
        TxStore::new(&tx)
            .unwrap()
            .put(digest, s_content::tag::BOOL_TRUE, &[])
            .unwrap();
        let mut reader = enabled(&tx);
        assert!(reader.checked_read(&digest).unwrap().is_some());
        tx.execute(
            "DELETE FROM s_content_nodes WHERE digest=?1",
            params![&digest[..]],
        )
        .unwrap();
        assert!(reader.checked_read(&digest).unwrap().is_none());
        tx.execute_batch("PRAGMA ignore_check_constraints=ON")
            .unwrap();
        tx.execute(
            "INSERT INTO s_content_nodes VALUES(?1, 256, x'')",
            params![&digest[..]],
        )
        .unwrap();
        let before = s_content::frame_calls_on_thread();
        assert_eq!(
            reader.checked_read(&digest).unwrap_err().code(),
            code::NODE_DIGEST
        );
        assert_eq!(
            s_content::frame_calls_on_thread(),
            before,
            "tag转换先于复用和F"
        );
        tx.execute_batch("DROP TABLE s_content_nodes").unwrap();
        assert_eq!(
            reader.checked_read(&digest).unwrap_err().code(),
            code::SOURCE
        );
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn same_material_external_commit_visible_between_short_reads() {
        let path =
            std::env::temp_dir().join(format!("nc-1394-material-{}.sqlite", std::process::id()));
        let mut conn = Connection::open(&path).unwrap();
        conn.execute_batch(super::super::v2::SCHEMA_V2).unwrap();
        conn.execute(
            "INSERT INTO s_protocol_meta VALUES(1, 's-session/3', '1', 'clock', '{}', 1, 'accept')",
            [],
        )
        .unwrap();
        conn.execute_batch("PRAGMA journal_mode=WAL").unwrap();
        let digest = s_content::frame(s_content::tag::BOOL_TRUE, &[]);
        {
            let tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            TxStore::new(&tx)
                .unwrap()
                .put(digest, s_content::tag::BOOL_TRUE, &[])
                .unwrap();
            tx.commit().unwrap();
        }
        let external = Connection::open(&path).unwrap();
        // 私有夹具接受 Connection，不扩大生产new；每次SELECT是独立短读，无长事务旧快照。
        let mut reader = ReadStore {
            conn: &conn,
            same_material: Some(SameMaterial::default()),
            clean_immediate: None,
            frames: None,
            batch_depth: 0,
        };
        assert!(reader.checked_read(&digest).unwrap().is_some());
        external
            .execute(
                "UPDATE s_content_nodes SET body=x'01' WHERE digest=?1",
                params![&digest[..]],
            )
            .unwrap();
        assert_eq!(
            reader.checked_read(&digest).unwrap_err().code(),
            code::NODE_DIGEST
        );
        external
            .execute(
                "UPDATE s_content_nodes SET body=x'',tag=?1 WHERE digest=?2",
                params![s_content::tag::BOOL_FALSE, &digest[..]],
            )
            .unwrap();
        assert_eq!(
            reader.checked_read(&digest).unwrap_err().code(),
            code::NODE_DIGEST
        );
        drop(reader);
        drop(external);
        drop(conn);
        std::fs::remove_file(path).unwrap();
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn same_material_qualification_full_and_oversized_keep_strict_checks() {
        let tag = s_content::tag::BYTES_CHUNK;
        let digest = s_content::frame(tag, &[1, 2]);
        let mut material = SameMaterial::default();
        for _ in 0..2 {
            let before = s_content::frame_calls_on_thread();
            material
                .check_with_limits(&digest, tag, vec![1, 2], 1, 1)
                .unwrap();
            assert_eq!(s_content::frame_calls_on_thread() - before, 1);
        }
        assert!(material.frames.is_empty());
        material
            .check_with_limits(&digest, tag, vec![1, 2], 2, 1)
            .unwrap();
        let second = s_content::frame(tag, &[3]);
        for _ in 0..2 {
            let before = s_content::frame_calls_on_thread();
            material
                .check_with_limits(&second, tag, vec![3], 2, 1)
                .unwrap();
            assert_eq!(s_content::frame_calls_on_thread() - before, 1);
        }
        assert_eq!(material.frames.len(), 1);
        assert_eq!(material.retained_capacity, 2);
        assert_eq!(
            material
                .check_with_limits(&second, tag, vec![4], 2, 1)
                .unwrap_err()
                .code(),
            code::NODE_DIGEST
        );
        assert_eq!(
            material
                .check_with_limits(&digest, tag, vec![2, 1], 2, 1)
                .unwrap_err()
                .code(),
            code::NODE_DIGEST
        );
        assert_eq!(material.retained_capacity, 0);
        assert!(material.frames.is_empty());
        material
            .check_with_limits(&second, tag, vec![3], 2, 1)
            .unwrap();
        assert_eq!(
            material.retained_capacity, 1,
            "移除坏素材正确回减，后续合法原件可保存"
        );
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn same_material_changed_root_and_node_role_still_use_current_verifier() {
        let mut conn = database("s-session/3");
        let tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let mut store = TxStore::new(&tx).unwrap();
        let value = s_content::write_value(&mut store, &s_content::Value::Bool(true)).unwrap();
        let replacement =
            s_content::write_value(&mut store, &s_content::Value::Bool(false)).unwrap();
        let array = s_content::write_value(
            &mut store,
            &s_content::Value::Array(vec![s_content::Value::Bool(true)]),
        )
        .unwrap();
        let leaf = s_content::frame(s_content::tag::SEQ_LEAF, &value.digest);
        let mut reader = enabled(&tx);
        s_content::verify(&mut reader, &value.content_ref()).unwrap();
        assert_eq!(
            reader
                .checked_read(&replacement.digest)
                .unwrap()
                .unwrap()
                .digest(),
            &replacement.digest
        );
        let mut wrong_header = value.content_ref();
        wrong_header.root = s_content::root_string(&replacement.digest);
        wrong_header.kind = s_content::Kind::String;
        assert!(s_content::verify(&mut reader, &wrong_header).is_err());
        s_content::verify(&mut reader, &array.content_ref()).unwrap();
        assert!(reader
            .same_material
            .as_ref()
            .unwrap()
            .frames
            .contains_key(&leaf));
        let before = s_content::frame_calls_on_thread();
        let err = s_content::verify(
            &mut reader,
            &s_content::ContentRef::new(s_content::Kind::Bool, &leaf, None),
        )
        .unwrap_err();
        assert_eq!(err.code(), code::VALUE_KIND);
        assert_eq!(
            s_content::frame_calls_on_thread(),
            before,
            "复用F但当前Value角色仍拒绝"
        );
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn checked_sqlite_read_hashes_once_and_rechecks_current_row() {
        let mut conn = database("s-session/3");
        let tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let digest = s_content::frame(s_content::tag::BOOL_TRUE, &[]);
        TxStore::new(&tx)
            .unwrap()
            .put(digest, s_content::tag::BOOL_TRUE, &[])
            .unwrap();
        let mut reader = ReadStore::new(&tx).unwrap();
        for _ in 0..2 {
            let before = s_content::frame_calls_on_thread();
            let checked = reader.checked_read(&digest).unwrap().unwrap();
            assert_eq!(checked.digest(), &digest);
            assert_eq!(s_content::frame_calls_on_thread() - before, 1);
        }
        tx.execute(
            "UPDATE s_content_nodes SET body=x'01' WHERE digest=?1",
            params![&digest[..]],
        )
        .unwrap();
        assert_eq!(
            reader.checked_read(&digest).err().unwrap().code(),
            code::NODE_DIGEST
        );
        tx.execute(
            "UPDATE s_content_nodes SET tag=?1,body=x'' WHERE digest=?2",
            params![s_content::tag::BOOL_FALSE, &digest[..]],
        )
        .unwrap();
        assert_eq!(
            reader.checked_read(&digest).err().unwrap().code(),
            code::NODE_DIGEST
        );
        tx.execute(
            "DELETE FROM s_content_nodes WHERE digest=?1",
            params![&digest[..]],
        )
        .unwrap();
        let before = s_content::frame_calls_on_thread();
        assert!(reader.checked_read(&digest).unwrap().is_none());
        assert_eq!(s_content::frame_calls_on_thread(), before);
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_scoped_shared_hot_cache_respects_same_material_and_invalidation() {
        let path = std::env::temp_dir().join(format!(
            "nc-scoped-hot-{}-{}.sqlite",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let mut conn = Connection::open(&path).unwrap();
        conn.execute_batch(super::super::v2::SCHEMA_V2).unwrap();
        conn.execute(
            "INSERT INTO s_protocol_meta VALUES(1, 's-session/3', '1', 'clock', '{}', 1, 'accept')",
            [],
        )
        .unwrap();
        let mut digests = Vec::new();
        {
            let tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            let mut sink = TxStore::new(&tx).unwrap();
            for i in 0u32..300 {
                let b = i.to_le_bytes();
                let d = s_content::frame(s_content::tag::BYTES_CHUNK, &b);
                sink.put(d, s_content::tag::BYTES_CHUNK, &b).unwrap();
                digests.push((d, b));
            }
            tx.commit().unwrap();
        }
        {
            let tx = conn.transaction().unwrap();
            let snap = ReadSnapshot::new(&tx);
            let mut plain = snap.store().unwrap();
            // Populate > 256 entries so SnapshotFrames holds a multi-page snapshot table.
            for (d, b) in &digests {
                let got = plain.checked_read_scoped(d).unwrap().unwrap();
                assert_eq!(got.body(), b.as_slice());
            }
            // Without same_material, hit still re-runs F and avoids SQL.
            let f0 = s_content::frame_calls_on_thread();
            let (got, sql) = sql_reads_during(|| plain.checked_read_scoped(&digests[0].0).unwrap());
            assert_eq!(sql, 0);
            assert_eq!(s_content::frame_calls_on_thread() - f0, 1);
            assert_eq!(got.unwrap().body(), digests[0].1.as_slice());

            // With same_material, scoped hit is zero-SQL and zero-F.
            let mut sm = snap.store().unwrap();
            sm.enable_audit_same_material();
            let f1 = s_content::frame_calls_on_thread();
            let (got, sql) = sql_reads_during(|| sm.checked_read_scoped(&digests[0].0).unwrap());
            assert_eq!(sql, 0);
            assert_eq!(s_content::frame_calls_on_thread() - f1, 0);
            assert_eq!(got.unwrap().body(), digests[0].1.as_slice());

            // Mutation invalidates both frames and hot cache.
            tx.execute(
                "DELETE FROM s_content_nodes WHERE digest=?1",
                params![&digests[0].0[..]],
            )
            .unwrap();
            assert!(sm.checked_read_scoped(&digests[0].0).unwrap().is_none());
        }
        drop(conn);
        let _ = std::fs::remove_file(path);
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn checked_txstore_read_hashes_once_without_retaining_a_frame() {
        let mut conn = database("s-session/3");
        let tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let digest = s_content::frame(s_content::tag::BOOL_TRUE, &[]);
        let mut store = TxStore::new(&tx).unwrap();
        store.put(digest, s_content::tag::BOOL_TRUE, &[]).unwrap();
        let before = s_content::frame_calls_on_thread();
        assert_eq!(
            store.checked_read(&digest).unwrap().unwrap().digest(),
            &digest
        );
        assert_eq!(s_content::frame_calls_on_thread() - before, 1);
        tx.execute(
            "DELETE FROM s_content_nodes WHERE digest=?1",
            params![&digest[..]],
        )
        .unwrap();
        assert!(store.checked_read(&digest).unwrap().is_none());
    }

    /// 文件库（WAL）中提交一个节点；返回路径、连接与摘要。
    fn snapshot_fixture() -> (std::path::PathBuf, Connection, NodeDigest) {
        let path = std::env::temp_dir().join(format!(
            "nc-1890-snap-{}-{:?}.sqlite",
            std::process::id(),
            std::thread::current().id()
        ));
        let _ = std::fs::remove_file(&path);
        let mut conn = Connection::open(&path).unwrap();
        conn.execute_batch(super::super::v2::SCHEMA_V2).unwrap();
        conn.execute(
            "INSERT INTO s_protocol_meta VALUES(1, 's-session/3', '1', 'clock', '{}', 1, 'accept')",
            [],
        )
        .unwrap();
        conn.execute_batch("PRAGMA journal_mode=WAL").unwrap();
        let digest = s_content::frame(s_content::tag::BOOL_TRUE, &[]);
        let tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        TxStore::new(&tx)
            .unwrap()
            .put(digest, s_content::tag::BOOL_TRUE, &[])
            .unwrap();
        tx.commit().unwrap();
        (path, conn, digest)
    }
    fn sql_reads_during<T>(f: impl FnOnce() -> T) -> (T, u64) {
        let before = SQL_READS.with(std::cell::Cell::get);
        let value = f();
        (value, SQL_READS.with(std::cell::Cell::get) - before)
    }

    /// #1890：作用域内同一摘要第二次读不再发 SQL、F 照样重算；同一快照的另一个读者共用
    /// 原件表；Missing 不入表；作用域外的读者每次真读。
    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_reuses_checked_original_only_inside_scope() {
        let (path, mut conn, digest) = snapshot_fixture();
        {
            let tx = conn.transaction().unwrap();
            let snap = ReadSnapshot::new(&tx);
            let mut reader = snap.store().unwrap();
            let (first, sql) = sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
            assert_eq!(sql, 1);
            let frames = s_content::frame_calls_on_thread();
            let (second, sql) = sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
            assert_eq!(sql, 0, "同一快照内同一摘要不再发 SQL");
            assert_eq!(
                s_content::frame_calls_on_thread() - frames,
                1,
                "命中仍重新执行 F"
            );
            assert_eq!((first.tag(), first.body()), (second.tag(), second.body()));
            let found = NodeRead::Found {
                tag: s_content::tag::BOOL_TRUE,
                body: Vec::new(),
            };
            let mut other = snap.store().unwrap();
            assert_eq!(
                sql_reads_during(|| other.read(&digest).unwrap()),
                (found.clone(), 0)
            );
            let missing = s_content::frame(s_content::tag::BOOL_FALSE, &[]);
            for _ in 0..2 {
                let (read, sql) = sql_reads_during(|| reader.checked_read(&missing).unwrap());
                assert!(read.is_none());
                assert_eq!(sql, 1, "Missing 不入表，每次真读");
            }
            let mut outside = ReadStore::new(&tx).unwrap();
            for _ in 0..2 {
                assert_eq!(
                    sql_reads_during(|| outside.read(&digest).unwrap()),
                    (found.clone(), 1)
                );
            }
        }
        drop(conn);
        std::fs::remove_file(path).unwrap();
    }

    /// 作用域读者先真读一次、再确认第二次已命中（0 次 SQL），保证随后的断言确实在考验表。
    fn cached(reader: &mut ReadStore<'_>, digest: &NodeDigest) {
        assert!(reader.checked_read(digest).unwrap().is_some());
        let (frame, sql) = sql_reads_during(|| reader.checked_read(digest).unwrap());
        assert!(frame.is_some());
        assert_eq!(sql, 0, "已入表");
    }

    /// #1890 第二道防线。作用域代码拿不到事务；以下各测试由测试代码直接操作事务，模拟类型
    /// 边界被绕过（或事务出错自动回滚），要求表整表作废、读取与基线（每次真读）结果相同。
    ///
    /// 审查反例 A：本事务 DELETE（WRITE），以及 SAVEPOINT 内写、读、再 ROLLBACK TO。
    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_frames_drop_on_write_and_savepoint_rollback() {
        let (path, mut conn, digest) = snapshot_fixture();
        {
            let tx = conn.transaction().unwrap();
            let snap = ReadSnapshot::new(&tx);
            let mut reader = snap.store().unwrap();
            cached(&mut reader, &digest);
            tx.execute_batch("SAVEPOINT snap1890").unwrap();
            let fresh = s_content::frame(s_content::tag::BOOL_FALSE, &[]);
            TxStore::new(&tx)
                .unwrap()
                .put(fresh, s_content::tag::BOOL_FALSE, &[])
                .unwrap();
            assert!(reader.checked_read(&fresh).unwrap().is_some());
            assert!(reader.checked_read(&fresh).unwrap().is_some());
            tx.execute_batch("ROLLBACK TO snap1890; RELEASE snap1890")
                .unwrap();
            assert!(reader.checked_read(&fresh).unwrap().is_none());
            assert_eq!(reader.read(&fresh).unwrap(), NodeRead::Missing);
            tx.execute(
                "DELETE FROM s_content_nodes WHERE digest=?1",
                params![&digest[..]],
            )
            .unwrap();
            assert!(reader.checked_read(&digest).unwrap().is_none());
            assert_eq!(reader.read(&digest).unwrap(), NodeRead::Missing);
        }
        drop(conn);
        std::fs::remove_file(path).unwrap();
    }

    /// 审查反例 B：入表后 DROP TABLE，必须与基线一样报 SOURCE。
    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_frames_do_not_hide_dropped_table() {
        let (path, mut conn, digest) = snapshot_fixture();
        {
            let tx = conn.transaction().unwrap();
            let snap = ReadSnapshot::new(&tx);
            let mut reader = snap.store().unwrap();
            cached(&mut reader, &digest);
            tx.execute_batch("DROP TABLE s_content_nodes").unwrap();
            assert_eq!(
                reader.checked_read(&digest).unwrap_err().code(),
                code::SOURCE
            );
            assert_eq!(reader.read(&digest).unwrap_err().code(), code::SOURCE);
        }
        drop(conn);
        std::fs::remove_file(path).unwrap();
    }

    /// 审查反例 C（ABA）：经 SQL 结束事务，另一连接提交改写，再 BEGIN；新事务读前（NONE）
    /// 与读后（READ）都必须看见改写并报 NODE_DIGEST。改回原样后重新入表照常。
    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_frames_do_not_revive_across_transaction_restart() {
        let (path, mut conn, digest) = snapshot_fixture();
        let external = Connection::open(&path).unwrap();
        let set_body = |body: &[u8]| {
            external
                .execute(
                    "UPDATE s_content_nodes SET body=?1 WHERE digest=?2",
                    params![body, &digest[..]],
                )
                .unwrap();
        };
        {
            let tx = conn.transaction().unwrap();
            let snap = ReadSnapshot::new(&tx);
            let mut reader = snap.store().unwrap();
            cached(&mut reader, &digest);
            set_body(&[1]);
            assert!(
                reader.checked_read(&digest).unwrap().is_some(),
                "读快照内外部提交不可见"
            );
            tx.execute_batch("COMMIT; BEGIN").unwrap();
            assert_eq!(
                reader.checked_read(&digest).unwrap_err().code(),
                code::NODE_DIGEST
            );
            tx.execute_batch("COMMIT").unwrap();
            set_body(&[]);
            tx.execute_batch("BEGIN").unwrap();
            cached(&mut reader, &digest);
            tx.execute_batch("COMMIT").unwrap();
            set_body(&[1]);
            tx.execute_batch("BEGIN").unwrap();
            let _: i64 = tx
                .query_row("SELECT count(*) FROM s_protocol_meta", [], |r| r.get(0))
                .unwrap();
            assert_eq!(
                reader.checked_read(&digest).unwrap_err().code(),
                code::NODE_DIGEST
            );
            assert_eq!(reader.read(&digest).unwrap_err().code(), code::NODE_DIGEST);
        }
        drop(external);
        drop(conn);
        std::fs::remove_file(path).unwrap();
    }

    /// 回归：热态未命中遭遇 SOURCE 错误（清空语句槽）后跨事务进入新纪元，
    /// 先冷读其它摘要再读原摘要，绝不得将旧帧挂到新纪元，必须重读并报 NODE_DIGEST。
    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_frames_do_not_survive_read_error_across_epoch() {
        for use_scoped in [false, true] {
            let (path, mut conn, digest) = snapshot_fixture();
            let external = Connection::open(&path).unwrap();
            let other = s_content::frame(s_content::tag::BOOL_FALSE, &[]);
            {
                let tx = conn.transaction().unwrap();
                let snap = ReadSnapshot::new(&tx);
                let mut reader = snap.store().unwrap();
                cached(&mut reader, &digest);
                tx.progress_handler(1, Some(|| true)).unwrap();
                let err = if use_scoped {
                    reader.checked_read_scoped(&other).err().unwrap()
                } else {
                    reader.checked_read(&other).unwrap_err()
                };
                assert_eq!(err.code(), code::SOURCE, "use_scoped={use_scoped}");
                tx.progress_handler(0, None::<fn() -> bool>).unwrap();
                // SOURCE 错弃语句槽时必须同步清空旧帧
                assert_eq!(snap.cached_frame_count(), 0);
                tx.execute_batch("COMMIT").unwrap();
                external
                    .execute(
                        "UPDATE s_content_nodes SET body=x'01' WHERE digest=?1",
                        params![&digest[..]],
                    )
                    .unwrap();
                tx.execute_batch("BEGIN").unwrap();
                if use_scoped {
                    assert!(reader.checked_read_scoped(&other).unwrap().is_none());
                    assert_eq!(
                        reader.checked_read_scoped(&digest).err().unwrap().code(),
                        code::NODE_DIGEST
                    );
                } else {
                    assert!(reader.checked_read(&other).unwrap().is_none());
                    assert_eq!(
                        reader.checked_read(&digest).unwrap_err().code(),
                        code::NODE_DIGEST
                    );
                }
            }
            drop(external);
            drop(conn);
            std::fs::remove_file(path).unwrap();
        }
    }

    /// 复审反例 D/E/F：TEMP 同名表或视图遮蔽不带库名的 `s_content_nodes`，事务内新建（temp
    /// 写过）或事务之间在 autocommit 下新建再进入 READ，都必须与基线一样读 temp（这里为空）。
    /// temp 表由门 3 挡住；temp 视图由门 4 挡住（temp schema 变更令全部语句过期）。
    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_frames_do_not_survive_temp_shadow() {
        for ddl in [
            "CREATE TEMP TABLE s_content_nodes(digest BLOB PRIMARY KEY, tag INTEGER NOT NULL, body BLOB NOT NULL)",
            "CREATE TEMP VIEW s_content_nodes AS SELECT * FROM main.s_content_nodes WHERE 0",
        ] {
            for between_transactions in [false, true] {
                let (path, mut conn, digest) = snapshot_fixture();
                {
                    let tx = conn.transaction().unwrap();
                    let snap = ReadSnapshot::new(&tx);
                    let mut reader = snap.store().unwrap();
                    cached(&mut reader, &digest);
                    if between_transactions {
                        tx.execute_batch("COMMIT").unwrap();
                        tx.execute_batch(ddl).unwrap();
                        tx.execute_batch("BEGIN").unwrap();
                        let _: i64 = tx
                            .query_row("SELECT count(*) FROM s_protocol_meta", [], |r| r.get(0))
                            .unwrap();
                    } else {
                        tx.execute_batch(ddl).unwrap();
                    }
                    assert!(
                        reader.checked_read(&digest).unwrap().is_none(),
                        "{ddl} between={between_transactions}"
                    );
                    assert_eq!(reader.read(&digest).unwrap(), NodeRead::Missing);
                }
                drop(conn);
                std::fs::remove_file(path).unwrap();
            }
        }
    }

    /// 复审反例 G：新事务只读 temp（main 为 NONE），期间另一连接提交改写；不得复用，必须与
    /// 基线一样读到新正文并报 NODE_DIGEST。
    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_frames_require_main_snapshot_not_just_temp_read() {
        let (path, mut conn, digest) = snapshot_fixture();
        conn.execute_batch("CREATE TEMP TABLE t1890(x)").unwrap();
        let external = Connection::open(&path).unwrap();
        {
            let tx = conn.transaction().unwrap();
            let snap = ReadSnapshot::new(&tx);
            let mut reader = snap.store().unwrap();
            cached(&mut reader, &digest);
            tx.execute_batch("COMMIT").unwrap();
            external
                .execute(
                    "UPDATE s_content_nodes SET body=x'01' WHERE digest=?1",
                    params![&digest[..]],
                )
                .unwrap();
            tx.execute_batch("BEGIN").unwrap();
            let _: i64 = tx
                .query_row("SELECT count(*) FROM temp.t1890", [], |r| r.get(0))
                .unwrap();
            assert_eq!(
                reader.checked_read(&digest).unwrap_err().code(),
                code::NODE_DIGEST
            );
        }
        drop(external);
        drop(conn);
        std::fs::remove_file(path).unwrap();
    }

    /// 复审反例 H：入表后换成拒绝一切的 authorizer（节点读语句随之过期），必须与基线一样在
    /// 重新编译时被拒（SOURCE）；撤销后照旧读到。门本身只走 FFI，不调用授权器。
    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_frames_do_not_hide_authorizer_change() {
        use rusqlite::hooks::{AuthContext, Authorization};
        let (path, mut conn, digest) = snapshot_fixture();
        {
            let tx = conn.transaction().unwrap();
            let snap = ReadSnapshot::new(&tx);
            let mut reader = snap.store().unwrap();
            cached(&mut reader, &digest);
            let calls = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
            let seen = calls.clone();
            tx.authorizer(Some(move |_: AuthContext<'_>| {
                seen.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                Authorization::Allow
            }))
            .unwrap();
            assert_eq!(reader.snapshot_epoch(), None, "authorizer 更换令读语句过期");
            assert!(reader.checked_read(&digest).unwrap().is_some());
            let asked = calls.load(std::sync::atomic::Ordering::SeqCst);
            assert!(asked > 0, "重新编译读语句询问了授权器");
            cached(&mut reader, &digest);
            assert!(reader.snapshot_epoch().is_some());
            assert_eq!(
                calls.load(std::sync::atomic::Ordering::SeqCst),
                asked,
                "门与命中都不调用授权器"
            );
            tx.authorizer(Some(|_: AuthContext<'_>| Authorization::Deny))
                .unwrap();
            assert_eq!(
                reader.checked_read(&digest).unwrap_err().code(),
                code::SOURCE
            );
            assert_eq!(reader.read(&digest).unwrap_err().code(), code::SOURCE);
            tx.authorizer(None::<fn(AuthContext<'_>) -> Authorization>)
                .unwrap();
            assert!(reader.checked_read(&digest).unwrap().is_some());
        }
        drop(conn);
        std::fs::remove_file(path).unwrap();
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_preload_raw_staging_respects_epoch_corrupt_and_malformed_rows() {
        let (path, mut conn, valid) = snapshot_fixture();
        let corrupt = s_content::frame(s_content::tag::BYTES_CHUNK, b"good");
        let bad_tag = s_content::frame(s_content::tag::BYTES_CHUNK, b"tag");
        conn.execute_batch("PRAGMA ignore_check_constraints=ON")
            .unwrap();
        conn.execute(
            "INSERT INTO s_content_nodes(digest, tag, body) VALUES(?1, ?2, ?3)",
            params![
                &corrupt[..],
                i64::from(s_content::tag::BYTES_CHUNK),
                &b"evil"[..]
            ],
        )
        .unwrap();
        conn.execute(
            "INSERT INTO s_content_nodes(digest, tag, body) VALUES(?1, ?2, ?3)",
            params![&bad_tag[..], 256_i64, &b"tag"[..]],
        )
        .unwrap();
        {
            let tx = conn.transaction().unwrap();
            let snap = ReadSnapshot::new(&tx);
            snap.preload_unmetered_raw_nodes();
            let mut reader = snap.store().unwrap();
            reader.enable_audit_same_material();
            let sql_before = sql_reads_on_thread();
            let f_before = s_content::frame_calls_on_thread();
            assert!(reader.checked_read_scoped(&valid).unwrap().is_some());
            assert_eq!(sql_reads_on_thread(), sql_before, "预加载命中不发单条 SQL");
            assert_eq!(s_content::frame_calls_on_thread() - f_before, 1);
            assert!(reader.checked_read_scoped(&valid).unwrap().is_some());
            assert_eq!(
                s_content::frame_calls_on_thread() - f_before,
                1,
                "晋升后 same_material 命中不重算 F"
            );
            assert_eq!(
                reader.checked_read_scoped(&corrupt).err().unwrap().code(),
                code::NODE_DIGEST,
                "可达坏正文仍按原错误码拒绝"
            );
            let expected_bad_tag = ReadStore::new(&tx)
                .unwrap()
                .checked_read_scoped(&bad_tag)
                .err()
                .unwrap()
                .code();
            assert_eq!(
                reader.checked_read_scoped(&bad_tag).err().unwrap().code(),
                expected_bad_tag,
                "非法 tag 行跳过预加载并回退原 SQL 拒绝"
            );
            tx.execute(
                "UPDATE s_content_nodes SET body=x'01' WHERE digest=?1",
                params![&valid[..]],
            )
            .unwrap();
            assert_eq!(
                reader.checked_read_scoped(&valid).err().unwrap().code(),
                code::NODE_DIGEST,
                "写入推进纪元后 raw_staging 与 frames 立即失效"
            );
        }
        drop(conn);
        std::fs::remove_file(path).unwrap();
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_preload_raw_staging_handles_interrupt_pkless_duplicates_and_slab_release() {
        // 1. 扫描已读出非空有效前缀后被 progress_handler 中断：绝不安装半截前缀，随后点查仍报 SOURCE。
        {
            let (path, mut conn, valid) = snapshot_fixture();
            for i in 0u8..64 {
                let body = [i; 16];
                let d = s_content::frame(s_content::tag::BYTES_CHUNK, &body);
                conn.execute(
                    "INSERT INTO s_content_nodes(digest, tag, body) VALUES(?1, ?2, ?3)",
                    params![&d[..], i64::from(s_content::tag::BYTES_CHUNK), &body[..]],
                )
                .unwrap();
            }
            {
                let tx = conn.transaction().unwrap();
                let snap = ReadSnapshot::new(&tx);
                let mut reader = snap.store().unwrap();

                // 先标定：native_insert_can_preserve + 读出至少 1 行但未读完全部 65 行的精确 VM 进度阈值。
                let counter = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
                let c1 = counter.clone();
                tx.progress_handler(
                    1,
                    Some(move || {
                        c1.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                        false
                    }),
                )
                .unwrap();
                assert!(native_insert_can_preserve(&tx).unwrap());
                let ticks_after_gate = counter.load(std::sync::atomic::Ordering::SeqCst);
                let mut row1_ticks = 0usize;
                let mut total_rows = 0usize;
                {
                    let mut st = tx
                        .prepare("SELECT digest, tag, body FROM s_content_nodes")
                        .unwrap();
                    let mut rows = st.query([]).unwrap();
                    while rows.next().unwrap().is_some() {
                        total_rows += 1;
                        if total_rows == 1 {
                            row1_ticks = counter.load(std::sync::atomic::Ordering::SeqCst);
                        }
                    }
                }
                let ticks_all = counter.load(std::sync::atomic::Ordering::SeqCst);
                assert_eq!(total_rows, 65);
                assert!(row1_ticks > ticks_after_gate && ticks_all > row1_ticks);
                let cutoff = row1_ticks + (ticks_all - row1_ticks) / 2;

                // 实证该阈值确在产出非空前缀后触发 SQLITE_INTERRUPT。
                counter.store(0, std::sync::atomic::Ordering::SeqCst);
                let c2 = counter.clone();
                tx.progress_handler(
                    1,
                    Some(move || c2.fetch_add(1, std::sync::atomic::Ordering::SeqCst) >= cutoff),
                )
                .unwrap();
                assert!(native_insert_can_preserve(&tx).unwrap());
                let mut prefix_rows = 0usize;
                let mut saw_interrupt = false;
                {
                    let mut st = tx
                        .prepare("SELECT digest, tag, body FROM s_content_nodes")
                        .unwrap();
                    let mut rows = st.query([]).unwrap();
                    loop {
                        match rows.next() {
                            Ok(Some(_)) => prefix_rows += 1,
                            Ok(None) => break,
                            Err(_) => {
                                saw_interrupt = true;
                                break;
                            }
                        }
                    }
                }
                assert!(
                    saw_interrupt && prefix_rows >= 1 && prefix_rows < 65,
                    "cutoff={cutoff} 必须在非空前缀后中断（prefix_rows={prefix_rows}）"
                );

                // 用同一精确阈值运行 preload_unmetered_raw_nodes：必须丢弃半截前缀。
                counter.store(0, std::sync::atomic::Ordering::SeqCst);
                snap.preload_unmetered_raw_nodes();
                assert!(
                    snap.frames.borrow().raw_staging.index.is_empty(),
                    "中断扫描不得安装半截 raw_staging"
                );
                assert_eq!(
                    reader.checked_read_scoped(&valid).err().unwrap().code(),
                    code::SOURCE,
                    "中断后点查仍应观察到 SQLITE_INTERRUPT"
                );
                tx.progress_handler(0, None::<fn() -> bool>).unwrap();
            }
            drop(conn);
            std::fs::remove_file(path).unwrap();
        }

        // 2. 无主键坏库 + 覆盖索引（扫描首行与点查首行相反）与预先存在的 TEMP VIEW：
        //    预加载必须拒装，确保扫描计划差异或 temp 视图绝不改变读取语义。
        {
            let mut conn = Connection::open_in_memory().unwrap();
            conn.execute_batch(super::super::v2::SCHEMA_V2).unwrap();
            conn.execute(
                "INSERT INTO s_protocol_meta VALUES(1, 's-session/3', '1', 'clock', '{}', 1, 'accept')",
                [],
            )
            .unwrap();
            {
                let tx = conn.transaction().unwrap();
                init_schema(&tx).unwrap();
                tx.commit().unwrap();
            }
            conn.execute_batch(
                "DROP TABLE s_content_nodes;
                 CREATE TABLE s_content_nodes(digest BLOB, tag INTEGER, body BLOB);
                 CREATE INDEX idx_nodes_cov ON s_content_nodes(digest, tag, body);",
            )
            .unwrap();
            let d_aa = s_content::frame(1, b"aa");
            let d_bb = s_content::frame(2, b"bb");
            // 覆盖索引按 (digest, tag, body) 排序时 (1, "aa") 在前；表顺序 (2, "bb") 在前。
            for d in [d_aa, d_bb] {
                conn.execute(
                    "INSERT INTO s_content_nodes VALUES(?1, 2, ?2)",
                    params![&d[..], &b"bb"[..]],
                )
                .unwrap();
                conn.execute(
                    "INSERT INTO s_content_nodes VALUES(?1, 1, ?2)",
                    params![&d[..], &b"aa"[..]],
                )
                .unwrap();
            }

            let tx = conn.transaction().unwrap();
            let snap = ReadSnapshot::new(&tx);
            snap.preload_unmetered_raw_nodes();
            assert!(
                snap.frames.borrow().raw_staging.index.is_empty(),
                "无主键或带二级覆盖索引的节点表必须拒绝预加载"
            );
            let mut preloaded = snap.store().unwrap();
            let mut baseline = ReadStore::new(&tx).unwrap();
            assert_eq!(
                preloaded
                    .checked_read_scoped(&d_aa)
                    .unwrap()
                    .unwrap()
                    .body(),
                baseline.checked_read_scoped(&d_aa).unwrap().unwrap().body()
            );
            assert_eq!(
                preloaded.checked_read_scoped(&d_bb).err().unwrap().code(),
                baseline.checked_read_scoped(&d_bb).err().unwrap().code()
            );
        }

        // 2b. 预先存在的 TEMP VIEW s_content_nodes（投出真实有效节点）：预加载必须拒装，但普通点查仍可读出该节点。
        {
            let (path, mut conn, valid) = snapshot_fixture();
            conn.execute_batch(
                "CREATE TEMP VIEW s_content_nodes AS SELECT digest, tag, body FROM main.s_content_nodes",
            )
            .unwrap();
            {
                let tx = conn.transaction().unwrap();
                let snap = ReadSnapshot::new(&tx);
                snap.preload_unmetered_raw_nodes();
                assert!(
                    snap.frames.borrow().raw_staging.index.is_empty(),
                    "预先存在投出有效节点的 TEMP VIEW s_content_nodes 时不得安装 raw_staging"
                );
                let mut reader = snap.store().unwrap();
                assert!(reader.checked_read_scoped(&valid).unwrap().is_some());
            }
            drop(conn);
            std::fs::remove_file(path).unwrap();
        }

        // 3. 最后一个有效 staging 条目晋升后 slab 立即释放，且非空表扩容瞬间旧表+新表峰值超过 128 MiB 时拒收。
        {
            let (path, mut conn, valid) = snapshot_fixture();
            {
                let tx = conn.transaction().unwrap();
                let snap = ReadSnapshot::new(&tx);
                snap.preload_unmetered_raw_nodes();
                assert!(snap.frames.borrow().raw_staging.allocated_bytes() > 0);
                let mut reader = snap.store().unwrap();
                assert!(reader.checked_read_scoped(&valid).unwrap().is_some());
                assert_eq!(
                    snap.frames.borrow().raw_staging.allocated_bytes(),
                    0,
                    "全部有效节点晋升后 raw_staging slab 必须立即释放"
                );
                assert!(
                    snap.frames.borrow().allocated_bytes() <= SNAPSHOT_FRAME_BYTES,
                    "SnapshotFrames 实际分配必须不超过 128 MiB"
                );
            }
            // 填满一个真实非空哈希表（len == capacity, cur > 0），将剩余预算精确摆在
            // “仅计新表可通过、旧表+新表共存峰值超 128 MiB”之间，验证拒收且原表容量/条目不变。
            let mut f = SnapshotFrames::default();
            let mut idx = 0u32;
            loop {
                let body = idx.to_le_bytes();
                let frame = s_content::job::CheckedFrame::checked(
                    &s_content::frame(s_content::tag::BYTES_CHUNK, &body),
                    s_content::tag::BYTES_CHUNK,
                    body.to_vec(),
                )
                .unwrap();
                assert!(f.keep(frame.digest(), &frame));
                idx += 1;
                if f.frames.len() == f.frames.capacity() && f.frames.allocation_size() > 0 {
                    break;
                }
            }
            let cur = f.frames.allocation_size();
            let entry = std::mem::size_of::<(NodeDigest, s_content::job::SharedCheckedFrame)>() + 1;
            let next = cur.saturating_mul(2).max(16 * entry);
            let before_len = f.frames.len();
            let before_cap = f.frames.capacity();
            let extra_payload = shared_frame_heap_bytes(1);
            // 令预算剩余为 next + cur / 2：大于新表 next、小于旧新共存 cur + next。
            let budget_headroom = next + cur / 2;
            f.frames_payload_bytes = SNAPSHOT_FRAME_BYTES - budget_headroom - extra_payload;
            let extra = s_content::job::CheckedFrame::checked(
                &s_content::frame(s_content::tag::BYTES_CHUNK, b"z"),
                s_content::tag::BYTES_CHUNK,
                b"z".to_vec(),
            )
            .unwrap();
            assert!(
                !f.keep(extra.digest(), &extra),
                "非空表扩容瞬间旧表+新表峰值超过 128 MiB 时必须拒收"
            );
            assert_eq!(f.frames.len(), before_len);
            assert_eq!(f.frames.capacity(), before_cap);
            assert_eq!(f.frames.allocation_size(), cur);
            drop(conn);
            std::fs::remove_file(path).unwrap();
        }
    }

    /// #1890/#1875：干净 BEGIN IMMEDIATE（未写入）允许命中 SnapshotFrames，
    /// 并在 SAVEPOINT 写后回滚、DELETE、DROP TABLE、temp 遮蔽、authorizer 变更与跨事务 ABA 时立即失效。
    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_clean_immediate_reuses_and_drops_on_all_adversarial_mutations() {
        use rusqlite::config::DbConfig;
        use rusqlite::hooks::{AuthContext, Authorization};
        use rusqlite::TransactionBehavior;
        let (path, mut conn, digest) = snapshot_fixture();
        assert!(conn
            .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
            .unwrap());
        let external = Connection::open(&path).unwrap();
        {
            let tx = conn
                .transaction_with_behavior(TransactionBehavior::Immediate)
                .unwrap();
            let entry = tx.total_changes();
            let snap = ReadSnapshot::new_clean_immediate(&tx, entry);
            let mut reader = snap.store().unwrap();
            let (_, sql1) = sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
            assert_eq!(sql1, 1);
            let f0 = s_content::frame_calls_on_thread();
            let (_, sql2) = sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
            assert_eq!(sql2, 0);
            assert_eq!(
                s_content::frame_calls_on_thread() - f0,
                1,
                "命中仍重新执行 F"
            );

            tx.authorizer(Some(|_: AuthContext<'_>| Authorization::Deny))
                .unwrap();
            assert_eq!(
                reader.checked_read(&digest).unwrap_err().code(),
                code::SOURCE
            );
            tx.authorizer(None::<fn(AuthContext<'_>) -> Authorization>)
                .unwrap();
            cached(&mut reader, &digest);

            tx.execute_batch("SAVEPOINT imm1890").unwrap();
            let fresh = s_content::frame(s_content::tag::BOOL_FALSE, &[]);
            TxStore::new(&tx)
                .unwrap()
                .put(fresh, s_content::tag::BOOL_FALSE, &[])
                .unwrap();
            assert!(reader.checked_read(&fresh).unwrap().is_some());
            tx.execute_batch("ROLLBACK TO imm1890; RELEASE imm1890")
                .unwrap();
            assert!(reader.checked_read(&fresh).unwrap().is_none());
            assert_eq!(reader.read(&fresh).unwrap(), NodeRead::Missing);
            tx.execute(
                "DELETE FROM s_content_nodes WHERE digest=?1",
                params![&digest[..]],
            )
            .unwrap();
            assert!(reader.checked_read(&digest).unwrap().is_none());
        }
        {
            let tx = conn
                .transaction_with_behavior(TransactionBehavior::Immediate)
                .unwrap();
            let snap = ReadSnapshot::new_clean_immediate(&tx, tx.total_changes());
            let mut reader = snap.store().unwrap();
            cached(&mut reader, &digest);
            tx.execute_batch("COMMIT").unwrap();
            external
                .execute(
                    "UPDATE s_content_nodes SET body=x'01' WHERE digest=?1",
                    params![&digest[..]],
                )
                .unwrap();
            tx.execute_batch("BEGIN IMMEDIATE").unwrap();
            assert_eq!(
                reader.checked_read(&digest).unwrap_err().code(),
                code::NODE_DIGEST
            );
            tx.execute_batch("COMMIT").unwrap();
            external
                .execute(
                    "UPDATE s_content_nodes SET body=x'' WHERE digest=?1",
                    params![&digest[..]],
                )
                .unwrap();
            tx.execute_batch("BEGIN IMMEDIATE").unwrap();
            cached(&mut reader, &digest);
            tx.execute_batch(
                "CREATE TEMP VIEW s_content_nodes AS SELECT * FROM main.s_content_nodes WHERE 0",
            )
            .unwrap();
            assert!(reader.checked_read(&digest).unwrap().is_none());
        }
        drop(external);
        drop(conn);
        std::fs::remove_file(path).unwrap();
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_clean_immediate_reuses_after_temp_initialized_and_invalidates_on_temp_dml_ddl()
    {
        use rusqlite::config::DbConfig;
        use rusqlite::{ffi, TransactionBehavior};
        let (path, mut conn, digest) = snapshot_fixture();
        assert!(conn
            .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
            .unwrap());
        // 1. 先跑一次只读事务预加载，借 PRAGMA temp.table_list 初始化连接的 temp 库。
        {
            let tx = conn.transaction().unwrap();
            let snap = ReadSnapshot::new(&tx);
            snap.preload_unmetered_raw_nodes();
            assert_eq!(snap.frames.borrow().raw_staging.valid_count, 1);
            tx.commit().unwrap();
        }
        // 2. 紧接着开启 BEGIN IMMEDIATE：SQLite 会将 main 与已初始化的 temp 同时置为 SQLITE_TXN_WRITE。
        {
            let tx = conn
                .transaction_with_behavior(TransactionBehavior::Immediate)
                .unwrap();
            let entry = tx.total_changes();
            assert_eq!(
                unsafe { ffi::sqlite3_txn_state(tx.handle(), c"main".as_ptr()) },
                ffi::SQLITE_TXN_WRITE
            );
            assert_eq!(
                unsafe { ffi::sqlite3_txn_state(tx.handle(), c"temp".as_ptr()) },
                ffi::SQLITE_TXN_WRITE
            );
            let snap = ReadSnapshot::new_clean_immediate(&tx, entry);
            snap.preload_unmetered_raw_nodes();
            assert_eq!(
                snap.frames.borrow().raw_staging.valid_count,
                1,
                "temp 已初始化的干净 BEGIN IMMEDIATE 仍须安装预加载"
            );
            let mut reader = snap.store().unwrap();
            let f0 = s_content::frame_calls_on_thread();
            let (_, sql1) = sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
            assert_eq!(sql1, 0, "预加载命中不应再发 SQL 点查");
            assert_eq!(s_content::frame_calls_on_thread() - f0, 1);
            let (_, sql2) = sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
            assert_eq!(sql2, 0);
            assert_eq!(s_content::frame_calls_on_thread() - f0, 2);

            // 事务内建无关 TEMP 表（纯 DDL）：门 3 stmt.is_expired() 立即作废缓存。
            tx.execute_batch("CREATE TEMP TABLE unrelated_clean_imm_1875(x INTEGER);")
                .unwrap();
            let (_, sql3) = sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
            assert_eq!(sql3, 1, "纯 TEMP DDL 必须令 clean_immediate 缓存失效");
            tx.commit().unwrap();
        }
        // 3. 预先存在无关 TEMP 表时，新开 BEGIN IMMEDIATE 仍可预加载复用；一旦向 temp 表 DML，total_changes 推进立即作废。
        {
            let tx = conn
                .transaction_with_behavior(TransactionBehavior::Immediate)
                .unwrap();
            let entry = tx.total_changes();
            assert_eq!(
                unsafe { ffi::sqlite3_txn_state(tx.handle(), c"temp".as_ptr()) },
                ffi::SQLITE_TXN_WRITE
            );
            let snap = ReadSnapshot::new_clean_immediate(&tx, entry);
            snap.preload_unmetered_raw_nodes();
            assert_eq!(snap.frames.borrow().raw_staging.valid_count, 1);
            let mut reader = snap.store().unwrap();
            let (_, sql1) = sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
            assert_eq!(sql1, 0);
            tx.execute("INSERT INTO temp.unrelated_clean_imm_1875 VALUES (1)", [])
                .unwrap();
            assert_ne!(tx.total_changes(), entry);
            let (_, sql2) = sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
            assert_eq!(sql2, 1, "temp DML 推进 total_changes 后必须令缓存失效");
            tx.commit().unwrap();
        }
        drop(conn);
        std::fs::remove_file(path).unwrap();
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_clean_immediate_invalidates_on_main_ddl_rename_view_table_and_drop() {
        use rusqlite::config::DbConfig;
        use rusqlite::{ffi, TransactionBehavior};
        // 0. 未开启 SQLITE_DBCONFIG_DEFENSIVE 的连接必须默认拒装 clean_immediate 缓存（fail-closed）。
        {
            let (path, mut conn, digest) = snapshot_fixture();
            assert!(!conn
                .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, false)
                .unwrap());
            let tx = conn
                .transaction_with_behavior(TransactionBehavior::Immediate)
                .unwrap();
            let snap = ReadSnapshot::new_clean_immediate(&tx, tx.total_changes());
            snap.preload_unmetered_raw_nodes();
            assert_eq!(snap.frames.borrow().raw_staging.valid_count, 0);
            let mut reader = snap.store().unwrap();
            let (_, sql1) = sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
            let (_, sql2) = sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
            assert_eq!(sql1, 1);
            assert_eq!(sql2, 1);
            assert_eq!(snap.cached_frame_count(), 0);
            tx.rollback().unwrap();
            drop(conn);
            std::fs::remove_file(path).unwrap();
        }
        // 同时覆盖冷 temp、暖 temp，以及预加载 staging 与冷读 frames 两种安装形态。
        for warm_temp in [false, true] {
            for use_preload in [false, true] {
                // 1. main.s_content_nodes RENAME + 同名 main VIEW 替换：缓存必须立即作废并读到新视图（NODE_DIGEST），且不得对视图重装缓存。
                {
                    let (path, mut conn, digest) = snapshot_fixture();
                    assert!(conn
                        .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
                        .unwrap());
                    if warm_temp {
                        let tx = conn.transaction().unwrap();
                        let snap = ReadSnapshot::new(&tx);
                        snap.preload_unmetered_raw_nodes();
                        assert_eq!(snap.frames.borrow().raw_staging.valid_count, 1);
                        tx.commit().unwrap();
                    }
                    {
                        let tx = conn
                            .transaction_with_behavior(TransactionBehavior::Immediate)
                            .unwrap();
                        let entry = tx.total_changes();
                        assert_eq!(
                            unsafe { ffi::sqlite3_txn_state(tx.handle(), c"temp".as_ptr()) },
                            if warm_temp {
                                ffi::SQLITE_TXN_WRITE
                            } else {
                                ffi::SQLITE_TXN_NONE
                            }
                        );
                        let snap = ReadSnapshot::new_clean_immediate(&tx, entry);
                        if use_preload {
                            snap.preload_unmetered_raw_nodes();
                            assert_eq!(snap.frames.borrow().raw_staging.valid_count, 1);
                        }
                        let mut reader = snap.store().unwrap();
                        if !use_preload {
                            let (_, sql_cold) =
                                sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
                            assert_eq!(sql_cold, 1);
                            assert_eq!(snap.cached_frame_count(), 1);
                        }
                        let (_, sql_hit) =
                            sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
                        assert_eq!(sql_hit, 0);

                        tx.execute_batch(
                            "ALTER TABLE main.s_content_nodes RENAME TO old_nodes_1875;
                             CREATE VIEW main.s_content_nodes AS
                               SELECT digest, tag, x'01' AS body FROM old_nodes_1875;",
                        )
                        .unwrap();
                        assert_eq!(tx.total_changes(), entry);
                        let (err, sql_after) =
                            sql_reads_during(|| reader.checked_read(&digest).unwrap_err());
                        assert_eq!(
                            err.code(),
                            code::NODE_DIGEST,
                            "warm_temp={warm_temp} use_preload={use_preload}"
                        );
                        assert_eq!(sql_after, 1);
                        assert_eq!(snap.cached_frame_count(), 0);
                        assert_eq!(snap.frames.borrow().raw_staging.valid_count, 0);
                        tx.rollback().unwrap();
                    }
                    drop(conn);
                    std::fs::remove_file(path).unwrap();
                }

                // 2. main.s_content_nodes RENAME + 同名空真表替换：缓存必须立即作废并观测到 None。
                {
                    let (path, mut conn, digest) = snapshot_fixture();
                    assert!(conn
                        .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
                        .unwrap());
                    if warm_temp {
                        let tx = conn.transaction().unwrap();
                        let snap = ReadSnapshot::new(&tx);
                        snap.preload_unmetered_raw_nodes();
                        tx.commit().unwrap();
                    }
                    {
                        let tx = conn
                            .transaction_with_behavior(TransactionBehavior::Immediate)
                            .unwrap();
                        let entry = tx.total_changes();
                        let snap = ReadSnapshot::new_clean_immediate(&tx, entry);
                        if use_preload {
                            snap.preload_unmetered_raw_nodes();
                        }
                        let mut reader = snap.store().unwrap();
                        let _ = reader.checked_read(&digest).unwrap().unwrap();
                        let (_, sql_hit) =
                            sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
                        assert_eq!(sql_hit, 0);

                        tx.execute_batch(
                            "ALTER TABLE main.s_content_nodes RENAME TO old_nodes_tbl;
                             CREATE TABLE main.s_content_nodes(
                               digest BLOB PRIMARY KEY,
                               tag INTEGER NOT NULL,
                               body BLOB NOT NULL
                             ) WITHOUT ROWID;",
                        )
                        .unwrap();
                        assert_eq!(tx.total_changes(), entry);
                        let (found, sql_after) =
                            sql_reads_during(|| reader.checked_read(&digest).unwrap());
                        assert!(
                            found.is_none(),
                            "warm_temp={warm_temp} use_preload={use_preload}"
                        );
                        assert_eq!(sql_after, 1);
                        tx.rollback().unwrap();
                    }
                    drop(conn);
                    std::fs::remove_file(path).unwrap();
                }

                // 3. DROP TABLE main.s_content_nodes：缓存必须立即作废并报 SOURCE。
                {
                    let (path, mut conn, digest) = snapshot_fixture();
                    assert!(conn
                        .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
                        .unwrap());
                    if warm_temp {
                        let tx = conn.transaction().unwrap();
                        let snap = ReadSnapshot::new(&tx);
                        snap.preload_unmetered_raw_nodes();
                        tx.commit().unwrap();
                    }
                    {
                        let tx = conn
                            .transaction_with_behavior(TransactionBehavior::Immediate)
                            .unwrap();
                        let entry = tx.total_changes();
                        let snap = ReadSnapshot::new_clean_immediate(&tx, entry);
                        if use_preload {
                            snap.preload_unmetered_raw_nodes();
                        }
                        let mut reader = snap.store().unwrap();
                        let _ = reader.checked_read(&digest).unwrap().unwrap();
                        let (_, sql_hit) =
                            sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
                        assert_eq!(sql_hit, 0);

                        tx.execute_batch("DROP TABLE main.s_content_nodes;")
                            .unwrap();
                        assert_eq!(tx.total_changes(), entry);
                        let (err, sql_after) =
                            sql_reads_during(|| reader.checked_read(&digest).unwrap_err());
                        assert_eq!(
                            err.code(),
                            code::SOURCE,
                            "warm_temp={warm_temp} use_preload={use_preload}"
                        );
                        assert_eq!(sql_after, 1);
                        tx.rollback().unwrap();
                    }
                    drop(conn);
                    std::fs::remove_file(path).unwrap();
                }

                // 4. DROP + 同名 main VIEW 替换 + 尝试 PRAGMA main.schema_version 写回原值：
                //    DEFENSIVE 阻止 cookie 写回，热缓存必失效并读到新视图（NODE_DIGEST）。
                {
                    let (path, mut conn, digest) = snapshot_fixture();
                    assert!(conn
                        .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
                        .unwrap());
                    if warm_temp {
                        let tx = conn.transaction().unwrap();
                        let snap = ReadSnapshot::new(&tx);
                        snap.preload_unmetered_raw_nodes();
                        tx.commit().unwrap();
                    }
                    {
                        let tx = conn
                            .transaction_with_behavior(TransactionBehavior::Immediate)
                            .unwrap();
                        let entry = tx.total_changes();
                        let sv0: i64 = tx
                            .query_row("PRAGMA main.schema_version", [], |r| r.get(0))
                            .unwrap();
                        let snap = ReadSnapshot::new_clean_immediate(&tx, entry);
                        if use_preload {
                            snap.preload_unmetered_raw_nodes();
                            assert_eq!(snap.frames.borrow().raw_staging.valid_count, 1);
                        }
                        let mut reader = snap.store().unwrap();
                        let _ = reader.checked_read(&digest).unwrap().unwrap();
                        let (_, sql_hit) =
                            sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
                        assert_eq!(sql_hit, 0);

                        let hex_digest: String =
                            digest.iter().map(|b| format!("{b:02x}")).collect();
                        let tag_val = i64::from(s_content::tag::BYTES_CHUNK);
                        tx.execute_batch(&format!(
                            "DROP TABLE main.s_content_nodes;
                             CREATE VIEW main.s_content_nodes AS
                               SELECT X'{hex_digest}' AS digest, {tag_val} AS tag, X'01' AS body;
                             PRAGMA main.schema_version = {sv0};"
                        ))
                        .unwrap();
                        let sv1: i64 = tx
                            .query_row("PRAGMA main.schema_version", [], |r| r.get(0))
                            .unwrap();
                        assert!(
                            sv1 > sv0,
                            "DEFENSIVE 下 schema_version 写回必须退化为 no-op"
                        );
                        assert_eq!(tx.total_changes(), entry);
                        let (err, sql_after) =
                            sql_reads_during(|| reader.checked_read(&digest).unwrap_err());
                        assert_eq!(
                            err.code(),
                            code::NODE_DIGEST,
                            "warm_temp={warm_temp} use_preload={use_preload}"
                        );
                        assert_eq!(sql_after, 1);
                        assert_eq!(snap.cached_frame_count(), 0);
                        tx.rollback().unwrap();
                    }
                    drop(conn);
                    std::fs::remove_file(path).unwrap();
                }

                // 5. 运行期通过 C API 关闭 SQLITE_DBCONFIG_DEFENSIVE：热缓存立即失效回退 SQL。
                {
                    let (path, mut conn, digest) = snapshot_fixture();
                    assert!(conn
                        .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
                        .unwrap());
                    if warm_temp {
                        let tx = conn.transaction().unwrap();
                        let snap = ReadSnapshot::new(&tx);
                        snap.preload_unmetered_raw_nodes();
                        tx.commit().unwrap();
                    }
                    {
                        let tx = conn
                            .transaction_with_behavior(TransactionBehavior::Immediate)
                            .unwrap();
                        let entry = tx.total_changes();
                        let snap = ReadSnapshot::new_clean_immediate(&tx, entry);
                        if use_preload {
                            snap.preload_unmetered_raw_nodes();
                        }
                        let mut reader = snap.store().unwrap();
                        let _ = reader.checked_read(&digest).unwrap().unwrap();
                        let (_, sql_hit) =
                            sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
                        assert_eq!(sql_hit, 0);
                        assert!(!tx
                            .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, false)
                            .unwrap());
                        let (_, sql_after) =
                            sql_reads_during(|| reader.checked_read(&digest).unwrap().unwrap());
                        assert_eq!(sql_after, 1);
                        assert_eq!(snap.cached_frame_count(), 0);
                        tx.rollback().unwrap();
                    }
                    drop(conn);
                    std::fs::remove_file(path).unwrap();
                }
            }
        }
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_read_batch_pins_in_memory_and_fails_closed_on_miss_and_main_ddl() {
        use rusqlite::config::DbConfig;
        use rusqlite::TransactionBehavior;
        let (path, mut conn, digest) = snapshot_fixture();
        assert!(conn
            .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
            .unwrap());
        {
            let tx = conn
                .transaction_with_behavior(TransactionBehavior::Immediate)
                .unwrap();
            let entry = tx.total_changes();
            let snap = ReadSnapshot::new_clean_immediate(&tx, entry);
            snap.preload_unmetered_raw_nodes();
            let mut reader = snap.store().unwrap();
            reader.enable_audit_same_material();

            // 1. 批内嵌套进入与退出：纯内存命中不走 SQL，退出后 batch_depth 归零。
            assert!(reader.enter_read_batch());
            assert_eq!(reader.batch_depth, 1);
            assert!(reader.enter_read_batch());
            assert_eq!(reader.batch_depth, 2);
            let (hit, sql_hit) =
                sql_reads_during(|| reader.checked_read_scoped(&digest).unwrap().unwrap());
            assert_eq!(sql_hit, 0);
            assert_eq!(hit.digest(), &digest);
            assert_eq!(reader.batch_depth, 2);

            // 2. 批内遇 SQL 未命中：立即归零 batch_depth 并走完整四道门 + SQL。
            let missing = [0xAAu8; 32];
            assert!(reader.checked_read_scoped(&missing).unwrap().is_none());
            assert_eq!(reader.batch_depth, 0);
            reader.leave_read_batch();
            reader.leave_read_batch();
            assert_eq!(reader.batch_depth, 0);

            // 3. 通过 s_content::verify_refview 走完整批固定后，同事务 main DDL 仍立即令下一批失效。
            let cref = s_content::ContentRef {
                format: s_content::CONTENT_FORMAT.into(),
                root: s_content::root_string(&digest),
                kind: s_content::Kind::Bool,
                extent: None,
            };
            s_content::verify_refview(&mut reader, (&cref).into(), s_content::Mode::Public)
                .unwrap();
            assert_eq!(reader.batch_depth, 0);

            tx.execute_batch(
                "ALTER TABLE main.s_content_nodes RENAME TO old_nodes_batch_1875;
                 CREATE VIEW main.s_content_nodes AS
                   SELECT digest, tag, x'01' AS body FROM old_nodes_batch_1875;",
            )
            .unwrap();
            assert_eq!(tx.total_changes(), entry);
            assert!(!reader.enter_read_batch());
            assert_eq!(reader.batch_depth, 0);
            let err =
                s_content::verify_refview(&mut reader, (&cref).into(), s_content::Mode::Public)
                    .unwrap_err();
            assert_eq!(err.code(), s_content::code::NODE_DIGEST);
            tx.rollback().unwrap();
        }
        drop(conn);
        std::fs::remove_file(path).unwrap();
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_with_checked_read_slice_preserves_f_ddl_and_reentrancy() {
        use rusqlite::config::DbConfig;
        use rusqlite::TransactionBehavior;
        let (path, mut conn, short_digest) = snapshot_fixture();
        assert!(conn
            .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
            .unwrap());
        let large_body = vec![b'x'; 256];
        let large_digest = s_content::frame(s_content::tag::BYTES_CHUNK, &large_body);
        let corrupt_digest = s_content::frame(s_content::tag::BYTES_CHUNK, b"good");
        conn.execute_batch("PRAGMA ignore_check_constraints=ON")
            .unwrap();
        conn.execute(
            "INSERT INTO s_content_nodes(digest, tag, body) VALUES(?1, ?2, ?3)",
            params![
                &large_digest[..],
                i64::from(s_content::tag::BYTES_CHUNK),
                &large_body[..]
            ],
        )
        .unwrap();
        conn.execute(
            "INSERT INTO s_content_nodes(digest, tag, body) VALUES(?1, ?2, ?3)",
            params![
                &corrupt_digest[..],
                i64::from(s_content::tag::BYTES_CHUNK),
                &b"evil"[..]
            ],
        )
        .unwrap();
        {
            let tx = conn
                .transaction_with_behavior(TransactionBehavior::Immediate)
                .unwrap();
            let entry = tx.total_changes();
            let snap = ReadSnapshot::new_clean_immediate(&tx, entry);
            snap.preload_unmetered_raw_nodes();
            let mut reader = snap.store().unwrap();
            reader.enable_audit_same_material();

            // 1. 短节点（<= 128B）原地核 F 后不晋升至 frames，二次 same_material 命中零 F、零 SQL。
            let sql0 = sql_reads_on_thread();
            let f0 = s_content::frame_calls_on_thread();
            let mut seen_tag = 0u8;
            let mut seen_len = usize::MAX;
            assert!(reader
                .with_checked_read_slice(&short_digest, &mut |t, b| {
                    seen_tag = t;
                    seen_len = b.len();
                    Ok(())
                })
                .unwrap());
            assert_eq!((seen_tag, seen_len), (s_content::tag::BOOL_TRUE, 0));
            assert_eq!(sql_reads_on_thread() - sql0, 0);
            assert_eq!(s_content::frame_calls_on_thread() - f0, 1);
            assert_eq!(snap.cached_frame_count(), 0);
            assert!(reader
                .with_checked_read_slice(&short_digest, &mut |_, _| Ok(()))
                .unwrap());
            assert_eq!(s_content::frame_calls_on_thread() - f0, 1);

            // 2. 非 same_material 的 reader 读取已核短节点仍必须逐次重核 F。
            let mut strict_reader = snap.store().unwrap();
            assert!(strict_reader
                .with_checked_read_slice(&short_digest, &mut |_, _| Ok(()))
                .unwrap());
            assert_eq!(s_content::frame_calls_on_thread() - f0, 2);

            // 3. 大节点（> 128B）首次核 F 后晋升共享帧，二次 same_material 零 F、零 SQL。
            let f1 = s_content::frame_calls_on_thread();
            let mut got_large = Vec::new();
            assert!(reader
                .with_checked_read_slice(&large_digest, &mut |_, b| {
                    got_large.extend_from_slice(b);
                    Ok(())
                })
                .unwrap());
            assert_eq!(got_large, large_body);
            assert_eq!(s_content::frame_calls_on_thread() - f1, 1);
            assert_eq!(snap.cached_frame_count(), 1);
            assert!(reader
                .with_checked_read_slice(&large_digest, &mut |_, b| {
                    assert_eq!(b, large_body.as_slice());
                    Ok(())
                })
                .unwrap());
            assert_eq!(s_content::frame_calls_on_thread() - f1, 1);

            // 4. 损坏节点绝不置 verified=true，每次重读都按 NODE_DIGEST 拒绝且重算 F。
            let f2 = s_content::frame_calls_on_thread();
            for i in 1..=2 {
                let err = reader
                    .with_checked_read_slice(&corrupt_digest, &mut |_, _| Ok(()))
                    .unwrap_err();
                assert_eq!(err.code(), code::NODE_DIGEST);
                assert_eq!(s_content::frame_calls_on_thread() - f2, i);
            }

            // 5. visit 回调内重入同一 ReadSnapshot 的第二个 ReadStore 不得触发 RefCell 借用冲突。
            let mut other = snap.store().unwrap();
            assert!(reader
                .with_checked_read_slice(&short_digest, &mut |_, _| {
                    let frame = other.checked_read_scoped(&large_digest)?.unwrap();
                    assert_eq!(frame.body(), large_body.as_slice());
                    Ok(())
                })
                .unwrap());

            // 6. main DDL 立即令已核 raw_staging 与 frames 同时失效并报 NODE_DIGEST。
            tx.execute_batch(
                "ALTER TABLE main.s_content_nodes RENAME TO old_nodes_slice_1875;
                 CREATE VIEW main.s_content_nodes AS
                   SELECT digest, tag, x'01' AS body FROM old_nodes_slice_1875;",
            )
            .unwrap();
            let err = reader
                .with_checked_read_slice(&short_digest, &mut |_, _| Ok(()))
                .unwrap_err();
            assert_eq!(err.code(), code::NODE_DIGEST);
            tx.rollback().unwrap();
        }
        drop(conn);
        std::fs::remove_file(path).unwrap();
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn read_snapshot_read_batch_fails_closed_on_iterator_and_pathview_ddl_callbacks_and_unwind() {
        use rusqlite::config::DbConfig;
        use rusqlite::TransactionBehavior;

        // 1. Iterator::next() 在多根验证两根之间执行 main DDL，第二根不得沿陈旧内存缓存静默放行。
        {
            let (path, mut conn, digest) = snapshot_fixture();
            assert!(conn
                .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
                .unwrap());
            {
                let tx = conn
                    .transaction_with_behavior(TransactionBehavior::Immediate)
                    .unwrap();
                let entry = tx.total_changes();
                let snap = ReadSnapshot::new_clean_immediate(&tx, entry);
                snap.preload_unmetered_raw_nodes();
                let mut reader = snap.store().unwrap();
                reader.enable_audit_same_material();
                let cref = s_content::ContentRef {
                    format: s_content::CONTENT_FORMAT.into(),
                    root: s_content::root_string(&digest),
                    kind: s_content::Kind::Bool,
                    extent: None,
                };
                let mut memo = s_content::AuditPublicMemo::new();
                let refs = [0usize, 1usize].into_iter().map(|idx| {
                    if idx == 1 {
                        tx.execute_batch(
                            "ALTER TABLE main.s_content_nodes RENAME TO old_nodes_iter_1875;
                             CREATE VIEW main.s_content_nodes AS
                               SELECT digest, tag, x'01' AS body FROM old_nodes_iter_1875;",
                        )
                        .unwrap();
                    }
                    (&cref).into()
                });
                let err = memo.verify_public_refs(&mut reader, refs).unwrap_err();
                assert_eq!(err.code(), s_content::code::NODE_DIGEST);
                assert_eq!(reader.batch_depth, 0);
                tx.rollback().unwrap();
            }
            drop(conn);
            std::fs::remove_file(path).unwrap();
        }

        // 2. PathView::step(1) 回调执行 main DDL，lookup_path_view_native 不得绕过四道门。
        {
            let (path, mut conn, _) = snapshot_fixture();
            let obj_ref = {
                let tx = conn.transaction().unwrap();
                let mut store = TxStore::new(&tx).unwrap();
                let inner = vec![("b".to_string(), s_content::Value::Bool(true))];
                let outer = vec![("a".to_string(), s_content::Value::Object(inner))];
                let built =
                    s_content::write_value(&mut store, &s_content::Value::Object(outer)).unwrap();
                tx.commit().unwrap();
                built.content_ref()
            };
            assert!(conn
                .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
                .unwrap());
            {
                let tx = conn
                    .transaction_with_behavior(TransactionBehavior::Immediate)
                    .unwrap();
                let entry = tx.total_changes();
                let snap = ReadSnapshot::new_clean_immediate(&tx, entry);
                snap.preload_unmetered_raw_nodes();
                let mut reader = snap.store().unwrap();
                reader.enable_audit_same_material();

                struct DdlPathView<'a> {
                    tx: &'a Transaction<'a>,
                    fired: std::cell::Cell<bool>,
                }
                impl s_content::path::PathView for DdlPathView<'_> {
                    fn len(&self) -> usize {
                        2
                    }
                    fn step(&self, index: usize) -> Option<s_content::path::PathStepView<'_>> {
                        match index {
                            0 => Some(s_content::path::PathStepView::Field("a")),
                            1 => {
                                if !self.fired.replace(true) {
                                    self.tx
                                        .execute_batch(
                                            "ALTER TABLE main.s_content_nodes RENAME TO old_nodes_pv_1875;
                                             CREATE VIEW main.s_content_nodes AS
                                               SELECT digest, tag, x'01' AS body FROM old_nodes_pv_1875;",
                                        )
                                        .unwrap();
                                }
                                Some(s_content::path::PathStepView::Field("b"))
                            }
                            _ => None,
                        }
                    }
                }
                let pv = DdlPathView {
                    tx: &tx,
                    fired: std::cell::Cell::new(false),
                };
                let err =
                    s_content::path::lookup_path_view_native(&mut reader, (&obj_ref).into(), &pv)
                        .unwrap_err();
                assert_eq!(err.code(), s_content::code::NODE_DIGEST);
                assert_eq!(reader.batch_depth, 0);
                tx.rollback().unwrap();
            }
            drop(conn);
            std::fs::remove_file(path).unwrap();
        }

        // 3. 批内 panic / unwind 必须归零 batch_depth，后续 main DDL 仍被拒绝。
        {
            let (path, mut conn, digest) = snapshot_fixture();
            assert!(conn
                .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
                .unwrap());
            {
                let tx = conn
                    .transaction_with_behavior(TransactionBehavior::Immediate)
                    .unwrap();
                let entry = tx.total_changes();
                let snap = ReadSnapshot::new_clean_immediate(&tx, entry);
                snap.preload_unmetered_raw_nodes();
                let mut reader = snap.store().unwrap();
                reader.enable_audit_same_material();

                struct PanickingSource<'a, 't> {
                    inner: &'a mut ReadStore<'t>,
                    reads: usize,
                }
                impl s_content::NodeSource for PanickingSource<'_, '_> {
                    fn read(
                        &mut self,
                        digest: &NodeDigest,
                    ) -> Result<s_content::NodeRead, s_content::CodecError> {
                        self.reads += 1;
                        if self.reads == 1 {
                            panic!("synthetic unwind inside read batch");
                        }
                        self.inner.read(digest)
                    }
                    fn enter_read_batch(&mut self) -> bool {
                        self.inner.enter_read_batch()
                    }
                    fn leave_read_batch(&mut self) {
                        self.inner.leave_read_batch()
                    }
                }

                let cref = s_content::ContentRef {
                    format: s_content::CONTENT_FORMAT.into(),
                    root: s_content::root_string(&digest),
                    kind: s_content::Kind::Bool,
                    extent: None,
                };
                let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let mut src = PanickingSource {
                        inner: &mut reader,
                        reads: 0,
                    };
                    let _ = s_content::verify_refview(
                        &mut src,
                        (&cref).into(),
                        s_content::Mode::Public,
                    );
                }));
                assert!(panicked.is_err());
                assert_eq!(reader.batch_depth, 0);

                tx.execute_batch(
                    "ALTER TABLE main.s_content_nodes RENAME TO old_nodes_unwind_1875;
                     CREATE VIEW main.s_content_nodes AS
                       SELECT digest, tag, x'01' AS body FROM old_nodes_unwind_1875;",
                )
                .unwrap();
                let err =
                    s_content::verify_refview(&mut reader, (&cref).into(), s_content::Mode::Public)
                        .unwrap_err();
                assert_eq!(err.code(), s_content::code::NODE_DIGEST);
                tx.rollback().unwrap();
            }
            drop(conn);
            std::fs::remove_file(path).unwrap();
        }
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn read_snapshot_read_batch_disabled_for_closure_frontier_ddl_callback() {
        use rusqlite::config::DbConfig;
        use rusqlite::TransactionBehavior;

        let (path, mut conn, leaf_digest) = snapshot_fixture();
        let obj_ref = {
            let tx = conn.transaction().unwrap();
            let mut store = TxStore::new(&tx).unwrap();
            let built = s_content::write_value(
                &mut store,
                &s_content::Value::Object(vec![("a".to_string(), s_content::Value::Bool(true))]),
            )
            .unwrap();
            tx.commit().unwrap();
            built.content_ref()
        };
        let leaf_ref = s_content::ContentRef {
            format: s_content::CONTENT_FORMAT.into(),
            root: s_content::root_string(&leaf_digest),
            kind: s_content::Kind::Bool,
            extent: None,
        };
        assert!(conn
            .set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
            .unwrap());
        {
            let tx = conn
                .transaction_with_behavior(TransactionBehavior::Immediate)
                .unwrap();
            let entry = tx.total_changes();
            let snap = ReadSnapshot::new_clean_immediate(&tx, entry);
            snap.preload_unmetered_raw_nodes();
            let mut reader = snap.store().unwrap();
            reader.enable_audit_same_material();

            struct DdlFrontier<'a> {
                tx: &'a Transaction<'a>,
                target: NodeDigest,
                fired: std::cell::Cell<bool>,
            }
            impl s_content::closure_delta::Frontier for DdlFrontier<'_> {
                fn contains(
                    &self,
                    unit: s_content::closure_delta::Unit,
                ) -> Result<bool, s_content::CodecError> {
                    if unit.digest == self.target && !self.fired.replace(true) {
                        self.tx
                            .execute_batch(
                                "ALTER TABLE main.s_content_nodes RENAME TO old_nodes_fr_1875;
                                 CREATE VIEW main.s_content_nodes AS
                                   SELECT digest, tag, x'01' AS body FROM old_nodes_fr_1875;",
                            )
                            .unwrap();
                    }
                    Ok(false)
                }
            }

            let obj_digest = obj_ref.digest().unwrap();
            let frontier = DdlFrontier {
                tx: &tx,
                target: obj_digest,
                fired: std::cell::Cell::new(false),
            };
            let roots = [
                (&leaf_ref).into(),
                (&leaf_ref).into(),
                (&leaf_ref).into(),
                (&obj_ref).into(),
            ];
            let err =
                match s_content::closure_delta::probe_four_roots(&mut reader, roots, &frontier) {
                    Ok(_) => panic!("expected NODE_DIGEST after Frontier::contains main DDL"),
                    Err(err) => err,
                };
            assert_eq!(err.code(), s_content::code::NODE_DIGEST);
            assert_eq!(reader.batch_depth, 0);
            tx.rollback().unwrap();
        }
        drop(conn);
        std::fs::remove_file(path).unwrap();
    }

    // 使用 S 的实际协议元数据表形状；本夹具只证明节点存储，不证明完整 clock/session 初始化。
    fn database(protocol: &str) -> Connection {
        let conn = Connection::open_in_memory().unwrap();
        conn.execute_batch(super::super::v2::SCHEMA_V2).unwrap();
        conn.execute(
            "INSERT INTO s_protocol_meta VALUES(1, ?1, '1', 'test-clock', '{}', 1, 'accept')",
            params![protocol],
        )
        .unwrap();
        conn
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn native_read_lease_sql_f_headers_and_cold_lifecycle() {
        let mut conn = database("s-session/3");
        let mut tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let mut plain = TxStore::new(&tx).unwrap();
        let root = s_content::write_value(
            &mut plain,
            &s_content::Value::Array(vec![s_content::Value::Bool(true)]),
        )
        .unwrap()
        .content_ref();
        let b = s_content::frame(s_content::tag::BOOL_FALSE, &[]);
        plain.put(b, s_content::tag::BOOL_FALSE, &[]).unwrap();
        drop(plain);
        let digest = root.digest().unwrap();
        let before = sql_reads_on_thread();
        let f = s_content::frame_calls_on_thread();
        let mut ordinary = TxStore::new(&tx).unwrap();
        for _ in 0..8 {
            ordinary.checked_read(&digest).unwrap().unwrap();
        }
        drop(ordinary);
        assert_eq!(sql_reads_on_thread() - before, 8);
        assert_eq!(s_content::frame_calls_on_thread() - f, 8);
        let mut lease = NativeReadLease::new(&mut tx).unwrap();
        let before = sql_reads_on_thread();
        let f = s_content::frame_calls_on_thread();
        for _ in 0..8 {
            lease.checked_read(&digest).unwrap().unwrap();
        }
        assert_eq!(sql_reads_on_thread() - before, 1);
        assert_eq!(s_content::frame_calls_on_thread() - f, 1);
        // A 已成功读；B 的无写入 put 必须冷查 SQL/F，且保留 A 的成功读素材。
        for cached_b in [false, true] {
            if cached_b {
                lease.checked_read(&b).unwrap().unwrap();
            }
            let before = sql_reads_on_thread();
            let f = s_content::frame_calls_on_thread();
            lease.put(b, s_content::tag::BOOL_FALSE, &[]).unwrap();
            assert_eq!(sql_reads_on_thread() - before, 1, "put 总是实际 SELECT");
            assert_eq!(s_content::frame_calls_on_thread() - f, 2, "新旧原件各核 F");
            assert!(lease.material.frames.contains_key(&digest));
            lease.checked_read(&digest).unwrap().unwrap();
            assert_eq!(sql_reads_on_thread() - before, 1, "A 仍命中租约素材");
            assert_eq!(s_content::frame_calls_on_thread() - f, 2);
        }
        s_content::verify(&mut lease, &root).unwrap();
        for bad in [
            s_content::ContentRef {
                format: "bad".into(),
                ..root.clone()
            },
            s_content::ContentRef {
                kind: s_content::Kind::Object,
                ..root.clone()
            },
            s_content::ContentRef {
                extent: Some(2),
                ..root.clone()
            },
        ] {
            assert!(s_content::verify(&mut lease, &bad).is_err());
        }
        let missing = [0; 32];
        assert!(matches!(lease.read(&missing).unwrap(), NodeRead::Missing));
        assert!(!lease.material.frames.contains_key(&missing));
        drop(lease);
        let mut fresh = NativeReadLease::new(&mut tx).unwrap();
        assert!(fresh.material.frames.is_empty());
        let before = sql_reads_on_thread();
        fresh.checked_read(&digest).unwrap();
        assert_eq!(sql_reads_on_thread() - before, 1);
    }
    #[cfg(feature = "s_incremental")]
    #[test]
    fn tx_material_store_hits_recheck_f_and_preserve_across_clean_insert() {
        let mut conn = database("s-session/3");
        let mut tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        tx.execute_batch(
            "CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT);
             INSERT OR REPLACE INTO meta(key, value) VALUES('protocol_revision', 's-session/3');",
        )
        .unwrap();
        let a = s_content::frame(s_content::tag::BYTES_CHUNK, b"alpha");
        let b = s_content::frame(s_content::tag::BYTES_CHUNK, b"beta");
        TxStore::new(&tx)
            .unwrap()
            .put(a, s_content::tag::BYTES_CHUNK, b"alpha")
            .unwrap();
        let mut store = TxMaterialStore::new(&mut tx).unwrap();
        let sql0 = sql_reads_on_thread();
        let f0 = s_content::frame_calls_on_thread();
        assert_eq!(store.checked_read(&a).unwrap().unwrap().body(), b"alpha");
        assert_eq!(sql_reads_on_thread() - sql0, 1);
        assert_eq!(s_content::frame_calls_on_thread() - f0, 1);
        // 第二次命中免 SQL，但仍重新执行 F。
        let sql1 = sql_reads_on_thread();
        let f1 = s_content::frame_calls_on_thread();
        assert_eq!(store.checked_read(&a).unwrap().unwrap().body(), b"alpha");
        assert_eq!(sql_reads_on_thread() - sql1, 0);
        assert_eq!(
            s_content::frame_calls_on_thread() - f1,
            1,
            "命中仍重新执行 F"
        );
        // 纯新行写入仍冷查 SQL 并核新旧 F，且保留已缓存的 A。
        let sql2 = sql_reads_on_thread();
        let f2 = s_content::frame_calls_on_thread();
        store.put(b, s_content::tag::BYTES_CHUNK, b"beta").unwrap();
        assert_eq!(sql_reads_on_thread() - sql2, 1);
        assert_eq!(s_content::frame_calls_on_thread() - f2, 1);
        // 重复写入相同 B 仍执行 1 次 SQL + 2 次 F（新旧原件各核 F）。
        let sql3 = sql_reads_on_thread();
        let f3 = s_content::frame_calls_on_thread();
        store.put(b, s_content::tag::BYTES_CHUNK, b"beta").unwrap();
        assert_eq!(sql_reads_on_thread() - sql3, 1);
        assert_eq!(s_content::frame_calls_on_thread() - f3, 2, "新旧原件各核 F");
        // A 仍在缓存内，命中 0 SQL + 1 F。
        let sql4 = sql_reads_on_thread();
        let f4 = s_content::frame_calls_on_thread();
        assert_eq!(store.checked_read(&a).unwrap().unwrap().body(), b"alpha");
        assert_eq!(sql_reads_on_thread() - sql4, 0);
        assert_eq!(s_content::frame_calls_on_thread() - f4, 1);
        // 白名单只读查询（SnapshotQuery）不失效已缓存原件，命中仍为 0 SQL + 1 F。
        let mut stmt = store.prepare_readonly(SnapshotQuery::META_VALUE).unwrap();
        stmt.bind_text(1, "protocol_revision").unwrap();
        let mut row = stmt.next().unwrap().unwrap();
        assert_eq!(row.text(0).unwrap(), "s-session/3");
        drop(row);
        stmt.finalize().unwrap();
        let sql5 = sql_reads_on_thread();
        let f5 = s_content::frame_calls_on_thread();
        assert_eq!(store.checked_read(&a).unwrap().unwrap().body(), b"alpha");
        assert_eq!(sql_reads_on_thread() - sql5, 0);
        assert_eq!(s_content::frame_calls_on_thread() - f5, 1);
        // 阶段边界复核格式登记正常通过时不失效已缓存原件；若格式被破坏则立即拒绝。
        store.recheck_format().unwrap();
        let sql6 = sql_reads_on_thread();
        let f6 = s_content::frame_calls_on_thread();
        assert_eq!(store.checked_read(&a).unwrap().unwrap().body(), b"alpha");
        assert_eq!(sql_reads_on_thread() - sql6, 0);
        assert_eq!(s_content::frame_calls_on_thread() - f6, 1);
        drop(store);
        tx.execute(
            "UPDATE s_content_meta SET content_format = 'bad-format'",
            [],
        )
        .unwrap();
        let bad = TxMaterialStore::new(&mut tx);
        assert!(bad.is_err());
        // 同事务内中途被触发器破坏格式时，已有 TxMaterialStore 的 recheck_format 必须立即报错。
        tx.execute(
            "UPDATE s_content_meta SET content_format = ?1",
            params![s_content::CONTENT_FORMAT],
        )
        .unwrap();
        tx.execute_batch(
            "CREATE TRIGGER tamper_format AFTER INSERT ON s_content_nodes BEGIN UPDATE s_content_meta SET content_format = 'bad-format'; END;",
        )
        .unwrap();
        let c = s_content::frame(s_content::tag::BYTES_CHUNK, b"gamma");
        let mut store = TxMaterialStore::new(&mut tx).unwrap();
        store.put(c, s_content::tag::BYTES_CHUNK, b"gamma").unwrap();
        assert!(store.recheck_format().is_err());
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn tx_material_store_keeps_existing_put_and_invalidates_on_ddl_before_reprepare() {
        let mut conn = database("s-session/3");
        let mut tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let a = s_content::frame(s_content::tag::BYTES_CHUNK, b"alpha");
        let b = s_content::frame(s_content::tag::BYTES_CHUNK, b"beta");
        {
            let mut seed = TxStore::new(&tx).unwrap();
            seed.put(a, s_content::tag::BYTES_CHUNK, b"alpha").unwrap();
            seed.put(b, s_content::tag::BYTES_CHUNK, b"beta").unwrap();
        }
        {
            let mut store = TxMaterialStore::new(&mut tx).unwrap();
            // 既存行经 put 复核 F 且同原件后保留至缓存；随后 checked_read 命中免 SQL 但仍核 F。
            let sql0 = sql_reads_on_thread();
            let f0 = s_content::frame_calls_on_thread();
            store.put(b, s_content::tag::BYTES_CHUNK, b"beta").unwrap();
            assert_eq!(sql_reads_on_thread() - sql0, 1);
            assert_eq!(s_content::frame_calls_on_thread() - f0, 2);

            let sql1 = sql_reads_on_thread();
            let f1 = s_content::frame_calls_on_thread();
            assert_eq!(store.checked_read(&b).unwrap().unwrap().body(), b"beta");
            assert_eq!(sql_reads_on_thread() - sql1, 0);
            assert_eq!(s_content::frame_calls_on_thread() - f1, 1);
        }
        // 中途 DDL（同名 TEMP VIEW 遮蔽）必须令预编译 read_stmt 过期并在重编前停用缓存。
        let mut store = TxMaterialStore::new(&mut tx).unwrap();
        assert_eq!(store.checked_read(&a).unwrap().unwrap().body(), b"alpha");
        let sql2 = sql_reads_on_thread();
        assert_eq!(store.checked_read(&a).unwrap().unwrap().body(), b"alpha");
        assert_eq!(sql_reads_on_thread() - sql2, 0);
        // SAFETY：测试在同一事务内直接对底层 sqlite3 句柄执行 TEMP VIEW DDL 模拟外部 schema 变更。
        let ddl = c"CREATE TEMP VIEW s_content_nodes AS SELECT digest, tag, body FROM main.s_content_nodes WHERE 0";
        let rc = unsafe {
            rusqlite::ffi::sqlite3_exec(
                store.tx.handle(),
                ddl.as_ptr(),
                None,
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        };
        assert_eq!(rc, rusqlite::ffi::SQLITE_OK);
        let sql3 = sql_reads_on_thread();
        assert!(
            store.checked_read(&a).unwrap().is_none(),
            "DDL 使旧 read_stmt 过期后不得命中旧缓存"
        );
        assert_eq!(sql_reads_on_thread() - sql3, 1);
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn tx_material_store_read_batch_pins_hits_and_resets_on_miss_put_bypass_and_ddl() {
        let mut conn = database("s-session/3");
        let mut tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let a = s_content::frame(s_content::tag::BYTES_CHUNK, b"batch-a");
        let b = s_content::frame(s_content::tag::BYTES_CHUNK, b"batch-b");
        let missing = s_content::frame(s_content::tag::BYTES_CHUNK, b"batch-missing");
        {
            let mut seed = TxStore::new(&tx).unwrap();
            seed.put(a, s_content::tag::BYTES_CHUNK, b"batch-a")
                .unwrap();
        }
        let mut store = TxMaterialStore::new(&mut tx).unwrap();
        assert!(!store.enter_read_batch());
        assert_eq!(store.checked_read(&a).unwrap().unwrap().body(), b"batch-a");
        assert!(store.enter_read_batch());
        assert_eq!(store.batch_depth, 1);
        let sql0 = sql_reads_on_thread();
        let f0 = s_content::frame_calls_on_thread();
        assert_eq!(
            store.checked_read_scoped(&a).unwrap().unwrap().body(),
            b"batch-a"
        );
        assert_eq!(sql_reads_on_thread() - sql0, 0);
        assert_eq!(s_content::frame_calls_on_thread() - f0, 1);
        // 缓存未命中必须立即退批。
        assert!(store.checked_read_scoped(&missing).unwrap().is_none());
        assert_eq!(store.batch_depth, 0);
        // put 与 set_bypass_read_cache(true) 必须立即退批。
        assert!(store.enter_read_batch());
        assert_eq!(store.batch_depth, 1);
        store
            .put(b, s_content::tag::BYTES_CHUNK, b"batch-b")
            .unwrap();
        assert_eq!(store.batch_depth, 0);
        assert!(store.enter_read_batch());
        store.set_bypass_read_cache(true);
        assert_eq!(store.batch_depth, 0);
        assert!(!store.enter_read_batch());
        store.set_bypass_read_cache(false);
        assert!(store.enter_read_batch());
        store.leave_read_batch();
        assert_eq!(store.batch_depth, 0);
        // 批外 DDL 后 enter_read_batch 必须失败且读取 fail-closed 走 SQL。
        // SAFETY：测试在同一事务内直接执行 TEMP VIEW DDL 模拟外部 schema 变更。
        let ddl = c"CREATE TEMP VIEW s_content_nodes AS SELECT digest, tag, body FROM main.s_content_nodes WHERE 0";
        let rc = unsafe {
            rusqlite::ffi::sqlite3_exec(
                store.tx.handle(),
                ddl.as_ptr(),
                None,
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        };
        assert_eq!(rc, rusqlite::ffi::SQLITE_OK);
        assert!(!store.enter_read_batch());
        let sql1 = sql_reads_on_thread();
        assert!(store.checked_read_scoped(&a).unwrap().is_none());
        assert_eq!(sql_reads_on_thread() - sql1, 1);
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn tx_material_store_clears_on_put_error_and_respects_temp_shadow() {
        let mut conn = database("s-session/3");
        let mut tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let a = s_content::frame(s_content::tag::BYTES_CHUNK, b"alpha");
        let b = s_content::frame(s_content::tag::BYTES_CHUNK, b"beta");
        let c = s_content::frame(s_content::tag::BYTES_CHUNK, b"gamma");
        {
            let mut seed = TxStore::new(&tx).unwrap();
            seed.put(a, s_content::tag::BYTES_CHUNK, b"alpha").unwrap();
            seed.put(b, s_content::tag::BYTES_CHUNK, b"beta").unwrap();
        }
        {
            let mut store = TxMaterialStore::new(&mut tx).unwrap();
            assert!(store.checked_read(&a).unwrap().is_some());
            assert!(store.checked_read(&b).unwrap().is_some());
            // 错误 put（摘要不符）必须清空整张缓存，而不仅是驱逐目标摘要 b：回读另一已缓存摘要 a 必须走 SQL。
            assert!(store
                .put(b, s_content::tag::BYTES_CHUNK, b"tampered")
                .is_err());
            let sql0 = sql_reads_on_thread();
            assert_eq!(store.checked_read(&a).unwrap().unwrap().body(), b"alpha");
            assert_eq!(sql_reads_on_thread() - sql0, 1);
        }
        // 授权器仅拒绝/忽略 PRAGMA 时，缓存探针应降级关闭缓存而非中止普通读写。
        use rusqlite::hooks::{AuthAction, AuthContext, Authorization};
        for decision in [Authorization::Deny, Authorization::Ignore] {
            tx.authorizer(Some(move |ctx: AuthContext<'_>| match ctx.action {
                AuthAction::Pragma { .. } => decision,
                _ => Authorization::Allow,
            }))
            .unwrap();
            {
                let mut store = TxMaterialStore::new(&mut tx).unwrap();
                assert!(!store.gate.enabled);
                let sql0 = sql_reads_on_thread();
                assert_eq!(store.checked_read(&a).unwrap().unwrap().body(), b"alpha");
                assert_eq!(store.checked_read(&a).unwrap().unwrap().body(), b"alpha");
                assert_eq!(sql_reads_on_thread() - sql0, 2);
                store.put(c, s_content::tag::BYTES_CHUNK, b"gamma").unwrap();
            }
            tx.authorizer(None::<fn(AuthContext<'_>) -> Authorization>)
                .unwrap();
        }
        // TEMP 遮蔽 s_content_nodes 时不得启用缓存，照实返回 None。
        tx.execute_batch(
            "CREATE TEMP VIEW s_content_nodes AS SELECT * FROM main.s_content_nodes WHERE 0",
        )
        .unwrap();
        let mut shadowed = TxMaterialStore::new(&mut tx).unwrap();
        assert!(!shadowed.gate.enabled);
        assert!(shadowed.checked_read(&a).unwrap().is_none());
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn tx_public_memo_store_invalidates_on_trigger_effects_authorizer_temp_shadow_and_put_error() {
        for (trigger, retained, old_present, old_valid) in [
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN SELECT 1; END;", true, true, true),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN UPDATE s_content_nodes SET body=x'01' WHERE digest<>NEW.digest; END;", false, true, false),
            ("CREATE TEMP TRIGGER effect AFTER INSERT ON main.s_content_nodes BEGIN UPDATE s_content_nodes SET body=x'01' WHERE digest<>NEW.digest; END;", false, true, false),
            ("CREATE TABLE side(x); CREATE TRIGGER hop AFTER INSERT ON side BEGIN UPDATE s_content_nodes SET body=x'01'; END; CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN INSERT INTO side VALUES(1); END;", false, true, false),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN DELETE FROM s_content_nodes WHERE digest<>NEW.digest; END;", false, false, false),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN INSERT OR REPLACE INTO s_content_nodes SELECT digest,tag,x'01' FROM s_content_nodes WHERE digest<>NEW.digest; END;", false, true, false),
            ("CREATE TRIGGER effect BEFORE INSERT ON s_content_nodes BEGIN SELECT RAISE(IGNORE); END;", false, true, true),
            ("CREATE TRIGGER effect BEFORE INSERT ON s_content_nodes BEGIN UPDATE s_content_nodes SET body=x'01'; SELECT RAISE(IGNORE); END;", false, true, false),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN SELECT RAISE(IGNORE); END;", true, true, true),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN UPDATE s_content_nodes SET body=x'01' WHERE digest<>NEW.digest; SELECT RAISE(IGNORE); END;", false, true, false),
        ] {
            let mut conn = database("s-session/3");
            let mut tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            let (root_a, root_b, cold_b_reads) = {
                let mut seed = TxStore::new(&tx).unwrap();
                let shared = s_content::write_value(
                    &mut seed,
                    &s_content::Value::String("shared-leaf".into()),
                )
                .unwrap();
                let a = s_content::write_value(
                    &mut seed,
                    &s_content::Value::Array(vec![
                        s_content::Value::Edge(shared.digest),
                        s_content::Value::String("a".into()),
                    ]),
                )
                .unwrap()
                .content_ref();
                let b = s_content::write_value(
                    &mut seed,
                    &s_content::Value::Array(vec![
                        s_content::Value::Edge(shared.digest),
                        s_content::Value::String("b".into()),
                    ]),
                )
                .unwrap()
                .content_ref();
                let sql0 = sql_reads_on_thread();
                s_content::verify_refview(&mut seed, (&b).into(), s_content::Mode::Public).unwrap();
                let cold_b = sql_reads_on_thread() - sql0;
                (a, b, cold_b)
            };
            tx.execute_batch(trigger).unwrap();
            let mut store = TxPublicMemoStore::new(&mut tx).unwrap();
            assert!(store.gate.enabled, "{trigger}");
            let mut memo = s_content::AuditPublicMemo::new();
            store.verify_public_with_memo(&mut memo, &root_a).unwrap();
            assert!(!memo.is_empty(), "{trigger}");
            let extra = s_content::frame(s_content::tag::BYTES_CHUNK, b"trigger-write");
            store
                .put(extra, s_content::tag::BYTES_CHUNK, b"trigger-write")
                .unwrap();
            assert_eq!(store.gate.enabled, retained, "{trigger}");
            let sql0 = sql_reads_on_thread();
            let res = store.verify_public_with_memo(&mut memo, &root_b);
            let reads = sql_reads_on_thread() - sql0;
            if old_valid {
                res.unwrap();
                if retained {
                    assert!(
                        reads < cold_b_reads,
                        "良性触发器应复用已核共享节点，reads={reads} cold={cold_b_reads} ({trigger})"
                    );
                } else {
                    assert!(memo.is_empty(), "{trigger}");
                    assert_eq!(reads, cold_b_reads, "{trigger}");
                }
            } else if old_present {
                assert_eq!(res.unwrap_err().code(), code::NODE_DIGEST, "{trigger}");
                assert!(memo.is_empty(), "{trigger}");
            } else {
                assert_eq!(res.unwrap_err().code(), code::NODE_MISSING, "{trigger}");
                assert!(memo.is_empty(), "{trigger}");
            }
        }
        // 错误 put、PRAGMA 授权器拒绝/忽略、TEMP VIEW 遮蔽均必须禁用或清空跨写 memo。
        let mut conn = database("s-session/3");
        let mut tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let (root_a, cold_a_reads) = {
            let mut seed = TxStore::new(&tx).unwrap();
            let a = s_content::write_value(&mut seed, &s_content::Value::String("keep".into()))
                .unwrap()
                .content_ref();
            let sql0 = sql_reads_on_thread();
            s_content::verify_refview(&mut seed, (&a).into(), s_content::Mode::Public).unwrap();
            (a, sql_reads_on_thread() - sql0)
        };
        let bad_digest = s_content::frame(s_content::tag::BYTES_CHUNK, b"good");
        {
            let mut store = TxPublicMemoStore::new(&mut tx).unwrap();
            let mut memo = s_content::AuditPublicMemo::new();
            store.verify_public_with_memo(&mut memo, &root_a).unwrap();
            assert!(!memo.is_empty());
            assert!(store
                .put(bad_digest, s_content::tag::BYTES_CHUNK, b"tampered")
                .is_err());
            assert!(!store.gate.enabled);
            let sql0 = sql_reads_on_thread();
            store.verify_public_with_memo(&mut memo, &root_a).unwrap();
            assert!(memo.is_empty());
            assert_eq!(sql_reads_on_thread() - sql0, cold_a_reads);
        }
        use rusqlite::hooks::{AuthAction, AuthContext, Authorization};
        for decision in [Authorization::Deny, Authorization::Ignore] {
            tx.authorizer(Some(move |ctx: AuthContext<'_>| match ctx.action {
                AuthAction::Pragma { .. } => decision,
                _ => Authorization::Allow,
            }))
            .unwrap();
            {
                let mut store = TxPublicMemoStore::new(&mut tx).unwrap();
                assert!(!store.gate.enabled);
                let mut memo = s_content::AuditPublicMemo::new();
                store.verify_public_with_memo(&mut memo, &root_a).unwrap();
                assert!(memo.is_empty());
            }
            tx.authorizer(None::<fn(AuthContext<'_>) -> Authorization>)
                .unwrap();
        }
        tx.execute_batch(
            "CREATE TEMP VIEW s_content_nodes AS SELECT * FROM main.s_content_nodes WHERE 0",
        )
        .unwrap();
        let mut shadowed = TxPublicMemoStore::new(&mut tx).unwrap();
        assert!(!shadowed.gate.enabled);
        let mut memo = s_content::AuditPublicMemo::new();
        assert_eq!(
            shadowed
                .verify_public_with_memo(&mut memo, &root_a)
                .unwrap_err()
                .code(),
            code::NODE_MISSING
        );
        // 复用后门控失败（如 statement cache 容量为 0 导致 READ_NODE_SQL 未存活）：
        // 必须清空 memo 并对当前根立即回退冷核验（2 倍冷读数）。
        let mut conn_nocache = database("s-session/3");
        conn_nocache.set_prepared_statement_cache_capacity(0);
        let mut tx_nc = conn_nocache.transaction().unwrap();
        init_schema(&tx_nc).unwrap();
        let (root_nc, cold_nc_reads) = {
            let mut seed = TxStore::new(&tx_nc).unwrap();
            let a =
                s_content::write_value(&mut seed, &s_content::Value::String("post-gate".into()))
                    .unwrap()
                    .content_ref();
            let sql0 = sql_reads_on_thread();
            s_content::verify_refview(&mut seed, (&a).into(), s_content::Mode::Public).unwrap();
            (a, sql_reads_on_thread() - sql0)
        };
        let mut store_nc = TxPublicMemoStore::new(&mut tx_nc).unwrap();
        assert!(store_nc.gate.enabled);
        let mut memo_nc = s_content::AuditPublicMemo::new();
        let sql0 = sql_reads_on_thread();
        PublicMemoNodeStore::verify_public_with_memo(&mut store_nc, &mut memo_nc, &root_nc)
            .unwrap();
        assert!(memo_nc.is_empty());
        assert_eq!(
            sql_reads_on_thread() - sql0,
            cold_nc_reads * 2,
            "复用后门控失败必须立即对当前根执行冷核验"
        );
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn stage_preservation_gate_guards_tampering_temp_view_main_ddl_and_zero_cache() {
        use rusqlite::config::DbConfig;
        // 0. 未启用 SQLITE_DBCONFIG_DEFENSIVE 的连接必须 fail-closed 拒绝。
        {
            let mut conn = database("s-session/3");
            conn.set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, false)
                .unwrap();
            let tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            let mut gate = StagePreservationGate::probe(&tx);
            assert!(!gate.verify_at_changes(&tx, tx.total_changes()));
            tx.commit().unwrap();
        }

        // 1. 开启 SQLITE_DBCONFIG_DEFENSIVE：合法 INSERT 随精确 expected_changes 放行，
        //    绕过覆盖账的直接 UPDATE 与运行期关闭 DEFENSIVE 立即关门。
        {
            let mut conn = database("s-session/3");
            conn.set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
                .unwrap();
            let tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            let mut gate = StagePreservationGate::probe(&tx);
            assert!(gate.verify_at_changes(&tx, tx.total_changes()));
            {
                let mut store = TxStore::new(&tx).unwrap();
                s_content::write_value(&mut store, &s_content::Value::String("stage-ok".into()))
                    .unwrap();
            }
            let changes_after_insert = tx.total_changes();
            assert!(gate.verify_at_changes(&tx, changes_after_insert));

            tx.execute("UPDATE s_content_nodes SET body = body", [])
                .unwrap();
            assert!(!gate.verify_at_changes(&tx, changes_after_insert));
            assert!(!gate.verify_at_changes(&tx, tx.total_changes()));

            let mut gate_def = StagePreservationGate::probe(&tx);
            assert!(gate_def.verify_at_changes(&tx, tx.total_changes()));
            tx.set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, false)
                .unwrap();
            assert!(!gate_def.verify_at_changes(&tx, tx.total_changes()));
            tx.commit().unwrap();
        }

        // 2. 语句缓存容量为 0 + 活 TxStore 在 TEMP VIEW 之后重编 READ_NODE_SQL：
        //    私有 OwnedReadStmt 不受 StatementCache 驱逐或外部重编影响，必须拦截 TEMP VIEW。
        {
            let mut conn = database("s-session/3");
            conn.set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
                .unwrap();
            conn.set_prepared_statement_cache_capacity(0);
            let tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            let built = {
                let mut store = TxStore::new(&tx).unwrap();
                s_content::write_value(&mut store, &s_content::Value::String("temp-view".into()))
                    .unwrap()
            };
            let mut live_store = TxStore::new(&tx).unwrap();
            assert!(s_content::NodeSource::read(&mut live_store, &built.digest).is_ok());

            let mut gate = StagePreservationGate::probe(&tx);
            assert!(gate.verify_at_changes(&tx, tx.total_changes()));

            tx.execute_batch(
                "CREATE TEMP VIEW s_content_nodes AS SELECT * FROM main.s_content_nodes WHERE 0",
            )
            .unwrap();
            // 模拟生产闭包里外部 TxStore 先读并自动 finalize+重编新 READ_NODE_SQL。
            assert!(s_content::NodeSource::read(&mut live_store, &built.digest).is_ok());
            assert!(!gate.verify_at_changes(&tx, tx.total_changes()));
            tx.commit().unwrap();
        }

        // 3. 同事务 main DDL（ALTER TABLE RENAME + CREATE VIEW，total_changes 不变）必须拦截。
        {
            let mut conn = database("s-session/3");
            conn.set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
                .unwrap();
            let tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            let mut gate = StagePreservationGate::probe(&tx);
            let changes = tx.total_changes();
            assert!(gate.verify_at_changes(&tx, changes));
            tx.execute_batch(
                "ALTER TABLE main.s_content_nodes RENAME TO old_nodes; \
                 CREATE VIEW main.s_content_nodes AS SELECT digest, tag, x'01' AS body FROM old_nodes;",
            )
            .unwrap();
            assert_eq!(tx.total_changes(), changes);
            assert!(!gate.verify_at_changes(&tx, changes));
            tx.commit().unwrap();
        }

        // 4. 同事务 main DROP TABLE（total_changes 不变）必须拦截。
        {
            let mut conn = database("s-session/3");
            conn.set_db_config(DbConfig::SQLITE_DBCONFIG_DEFENSIVE, true)
                .unwrap();
            let tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            let mut gate = StagePreservationGate::probe(&tx);
            let changes = tx.total_changes();
            assert!(gate.verify_at_changes(&tx, changes));
            tx.execute_batch("DROP TABLE main.s_content_nodes;")
                .unwrap();
            assert_eq!(tx.total_changes(), changes);
            assert!(!gate.verify_at_changes(&tx, changes));
            tx.commit().unwrap();
        }
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn tx_material_store_public_memo_and_put_cache_respect_all_gates() {
        // 1. 纯新行写入缓存原件，随后读取 0 SQL + 1 F；重复写入仍冷查 SQL + 2 F。
        {
            let mut conn = database("s-session/3");
            let mut tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            let d = s_content::frame(s_content::tag::BYTES_CHUNK, b"fresh-node");
            let mut store = TxMaterialStore::new(&mut tx).unwrap();
            store
                .put(d, s_content::tag::BYTES_CHUNK, b"fresh-node")
                .unwrap();
            let sql0 = sql_reads_on_thread();
            let f0 = s_content::frame_calls_on_thread();
            assert_eq!(
                store.checked_read(&d).unwrap().unwrap().body(),
                b"fresh-node"
            );
            assert_eq!(sql_reads_on_thread() - sql0, 0);
            assert_eq!(s_content::frame_calls_on_thread() - f0, 1);
            // 绕过读缓存期间走真实 SQL 读取，恢复后既有缓存仍可命中。
            store.set_bypass_read_cache(true);
            let sql_bypass = sql_reads_on_thread();
            assert_eq!(
                store.checked_read(&d).unwrap().unwrap().body(),
                b"fresh-node"
            );
            assert_eq!(sql_reads_on_thread() - sql_bypass, 1);
            store.set_bypass_read_cache(false);
            let sql_resume = sql_reads_on_thread();
            assert_eq!(
                store.checked_read(&d).unwrap().unwrap().body(),
                b"fresh-node"
            );
            assert_eq!(sql_reads_on_thread() - sql_resume, 0);
            let sql1 = sql_reads_on_thread();
            let f1 = s_content::frame_calls_on_thread();
            store
                .put(d, s_content::tag::BYTES_CHUNK, b"fresh-node")
                .unwrap();
            assert_eq!(sql_reads_on_thread() - sql1, 1);
            assert_eq!(s_content::frame_calls_on_thread() - f1, 2);
        }
        // 2. 全部触发器变体下，TxMaterialStore 的 frames 缓存与 AuditPublicMemo 同步失效并冷核拒绝篡改。
        for (trigger, retained, old_present, old_valid) in [
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN SELECT 1; END;", true, true, true),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN UPDATE s_content_nodes SET body=x'01' WHERE digest<>NEW.digest; END;", false, true, false),
            ("CREATE TEMP TRIGGER effect AFTER INSERT ON main.s_content_nodes BEGIN UPDATE s_content_nodes SET body=x'01' WHERE digest<>NEW.digest; END;", false, true, false),
            ("CREATE TABLE side(x); CREATE TRIGGER hop AFTER INSERT ON side BEGIN UPDATE s_content_nodes SET body=x'01'; END; CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN INSERT INTO side VALUES(1); END;", false, true, false),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN DELETE FROM s_content_nodes WHERE digest<>NEW.digest; END;", false, false, false),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN INSERT OR REPLACE INTO s_content_nodes SELECT digest,tag,x'01' FROM s_content_nodes WHERE digest<>NEW.digest; END;", false, true, false),
            ("CREATE TRIGGER effect BEFORE INSERT ON s_content_nodes BEGIN SELECT RAISE(IGNORE); END;", false, true, true),
            ("CREATE TRIGGER effect BEFORE INSERT ON s_content_nodes BEGIN UPDATE s_content_nodes SET body=x'01'; SELECT RAISE(IGNORE); END;", false, true, false),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN SELECT RAISE(IGNORE); END;", true, true, true),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN UPDATE s_content_nodes SET body=x'01' WHERE digest<>NEW.digest; SELECT RAISE(IGNORE); END;", false, true, false),
        ] {
            let mut conn = database("s-session/3");
            let mut tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            let (root_a, root_b, cold_b_reads) = {
                let mut seed = TxStore::new(&tx).unwrap();
                let shared = s_content::write_value(
                    &mut seed,
                    &s_content::Value::String("shared-leaf".into()),
                )
                .unwrap();
                let a = s_content::write_value(
                    &mut seed,
                    &s_content::Value::Array(vec![
                        s_content::Value::Edge(shared.digest),
                        s_content::Value::String("a".into()),
                    ]),
                )
                .unwrap()
                .content_ref();
                let b = s_content::write_value(
                    &mut seed,
                    &s_content::Value::Array(vec![
                        s_content::Value::Edge(shared.digest),
                        s_content::Value::String("b".into()),
                    ]),
                )
                .unwrap()
                .content_ref();
                let sql0 = sql_reads_on_thread();
                s_content::verify_refview(&mut seed, (&b).into(), s_content::Mode::Public).unwrap();
                (a, b, sql_reads_on_thread() - sql0)
            };
            tx.execute_batch(trigger).unwrap();
            let mut store = TxMaterialStore::new(&mut tx).unwrap();
            let mut memo = s_content::AuditPublicMemo::new();
            PublicMemoNodeStore::verify_public_with_memo(&mut store, &mut memo, &root_a).unwrap();
            let extra = s_content::frame(s_content::tag::BYTES_CHUNK, b"trigger-probe");
            store
                .put(extra, s_content::tag::BYTES_CHUNK, b"trigger-probe")
                .unwrap();
            let sql0 = sql_reads_on_thread();
            let res = PublicMemoNodeStore::verify_public_with_memo(&mut store, &mut memo, &root_b);
            let reads = sql_reads_on_thread() - sql0;
            if retained {
                res.unwrap();
                assert!(reads < cold_b_reads, "{trigger}: reads={reads} cold={cold_b_reads}");
            } else if old_present && old_valid {
                res.unwrap();
                assert!(memo.is_empty(), "{trigger}: 写保持门失效后必须清空 memo");
                assert_eq!(reads, cold_b_reads, "{trigger}: 失效后必须完整冷读 SQL");
            } else {
                let err_code = res.unwrap_err().code().to_string();
                assert!(memo.is_empty(), "{trigger}: 失败后必须清空 memo");
                if old_present {
                    assert_eq!(err_code, code::NODE_DIGEST, "{trigger}");
                } else {
                    assert_eq!(err_code, code::NODE_MISSING, "{trigger}");
                }
            }
        }
        // 3. 复用后门控失败（无常驻 read_stmt 时）必须立即清空 memo 并对当前根冷核；
        //    普通情况下即使 rusqlite statement cache 容量为 0，自有 OwnedReadStmt 仍独立存活并正常工作。
        let mut conn_nc = database("s-session/3");
        conn_nc.set_prepared_statement_cache_capacity(0);
        let mut tx_nc = conn_nc.transaction().unwrap();
        init_schema(&tx_nc).unwrap();
        let (root_nc, cold_nc_reads) = {
            let mut seed = TxStore::new(&tx_nc).unwrap();
            let a =
                s_content::write_value(&mut seed, &s_content::Value::String("post-gate".into()))
                    .unwrap()
                    .content_ref();
            let sql0 = sql_reads_on_thread();
            s_content::verify_refview(&mut seed, (&a).into(), s_content::Mode::Public).unwrap();
            (a, sql_reads_on_thread() - sql0)
        };
        let mut store_nc = TxMaterialStore::new(&mut tx_nc).unwrap();
        assert!(store_nc.gate.enabled);
        assert!(store_nc.read_stmt.is_some());
        store_nc.read_stmt = None;
        let mut memo_nc = s_content::AuditPublicMemo::new();
        let sql0 = sql_reads_on_thread();
        PublicMemoNodeStore::verify_public_with_memo(&mut store_nc, &mut memo_nc, &root_nc)
            .unwrap();
        assert!(memo_nc.is_empty());
        assert_eq!(
            sql_reads_on_thread() - sql0,
            cold_nc_reads * 2,
            "复用后门控失败必须立即对当前根执行冷核验"
        );
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn native_insert_preserves_only_prior_other_reads_and_keeps_put_cold() {
        let mut conn = database("s-session/3");
        let mut tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let a = s_content::frame(s_content::tag::BOOL_TRUE, &[]);
        let b = s_content::frame(s_content::tag::BOOL_FALSE, &[]);
        TxStore::new(&tx)
            .unwrap()
            .put(a, s_content::tag::BOOL_TRUE, &[])
            .unwrap();
        let mut lease = NativeReadLease::new(&mut tx).unwrap();
        assert!(lease.insert_can_preserve);
        lease.checked_read(&a).unwrap();
        let sql = sql_reads_on_thread();
        let f = s_content::frame_calls_on_thread();
        let changes = lease.tx.total_changes();
        lease.put(b, s_content::tag::BOOL_FALSE, &[]).unwrap();
        assert_eq!(sql_reads_on_thread() - sql, 1);
        assert_eq!(
            s_content::frame_calls_on_thread() - f,
            1,
            "put 入参核 F；Missing 无旧 F"
        );
        assert_eq!(lease.tx.total_changes() - changes, 1, "实际 INSERT");
        assert!(lease.material.frames.contains_key(&a));
        assert!(
            !lease.material.frames.contains_key(&b),
            "禁止用 put 入参 seed"
        );
        lease.checked_read(&a).unwrap();
        assert_eq!(sql_reads_on_thread() - sql, 1);
        assert_eq!(s_content::frame_calls_on_thread() - f, 1);
        lease.checked_read(&b).unwrap();
        assert_eq!(sql_reads_on_thread() - sql, 2, "B 首读仍 cold");
        assert_eq!(s_content::frame_calls_on_thread() - f, 2);
        assert_eq!(lease.material.retained_capacity, 0);
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn native_insert_effects_cover_main_temp_indirect_delete_replace_and_ignore() {
        // pure SELECT / AFTER IGNORE 不改其它 digest，可复用；真正附加写即全清。
        for (trigger, retained, old_present, old_valid, target_present) in [
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN SELECT 1; END;", true, true, true, true),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN UPDATE s_content_nodes SET body=x'01' WHERE digest<>NEW.digest; END;", false, true, false, true),
            ("CREATE TEMP TRIGGER effect AFTER INSERT ON main.s_content_nodes BEGIN UPDATE s_content_nodes SET body=x'01' WHERE digest<>NEW.digest; END;", false, true, false, true),
            ("CREATE TABLE side(x); CREATE TRIGGER hop AFTER INSERT ON side BEGIN UPDATE s_content_nodes SET body=x'01'; END; CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN INSERT INTO side VALUES(1); END;", false, true, false, true),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN DELETE FROM s_content_nodes WHERE digest<>NEW.digest; END;", false, false, false, true),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN INSERT OR REPLACE INTO s_content_nodes SELECT digest,tag,x'01' FROM s_content_nodes WHERE digest<>NEW.digest; END;", false, true, false, true),
            ("CREATE TRIGGER effect BEFORE INSERT ON s_content_nodes BEGIN SELECT RAISE(IGNORE); END;", false, true, true, false),
            ("CREATE TRIGGER effect BEFORE INSERT ON s_content_nodes BEGIN UPDATE s_content_nodes SET body=x'01'; SELECT RAISE(IGNORE); END;", false, true, false, false),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN SELECT RAISE(IGNORE); END;", true, true, true, true),
            ("CREATE TRIGGER effect AFTER INSERT ON s_content_nodes BEGIN UPDATE s_content_nodes SET body=x'01' WHERE digest<>NEW.digest; SELECT RAISE(IGNORE); END;", false, true, false, true),
        ] {
            let mut conn = database("s-session/3");
            let mut tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            let a = s_content::frame(s_content::tag::BOOL_TRUE, &[]);
            let b = s_content::frame(s_content::tag::BOOL_FALSE, &[]);
            TxStore::new(&tx).unwrap().put(a, s_content::tag::BOOL_TRUE, &[]).unwrap();
            tx.execute_batch(trigger).unwrap();
            let mut lease = NativeReadLease::new(&mut tx).unwrap();
            assert!(lease.insert_can_preserve, "trigger 本身不预先排除：{trigger}");
            lease.checked_read(&a).unwrap();
            lease.put(b, s_content::tag::BOOL_FALSE, &[]).unwrap();
            assert_eq!(lease.material.frames.contains_key(&a), retained, "{trigger}");
            assert!(!lease.material.frames.contains_key(&b));
            assert!(!lease.poisoned);
            let target: bool = lease.tx.query_row("SELECT EXISTS(SELECT 1 FROM s_content_nodes WHERE digest=?1)", params![&b[..]], |r| r.get(0)).unwrap();
            assert_eq!(target, target_present, "{trigger}");
            let result = lease.checked_read(&a);
            if old_valid {
                assert!(result.unwrap().is_some(), "{trigger}");
            } else if old_present {
                assert_eq!(result.unwrap_err().code(), code::NODE_DIGEST, "{trigger}");
                assert!(lease.poisoned && lease.material.frames.is_empty());
            } else {
                assert!(result.unwrap().is_none(), "{trigger}");
            }
        }
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn native_insert_hidden_loaded_trigger_uses_actual_effects() {
        let mut conn = database("s-session/3");
        let mut tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let a = s_content::frame(s_content::tag::BOOL_TRUE, &[]);
        let b = s_content::frame(s_content::tag::BOOL_FALSE, &[]);
        TxStore::new(&tx)
            .unwrap()
            .put(a, s_content::tag::BOOL_TRUE, &[])
            .unwrap();
        tx.execute_batch("CREATE TRIGGER hidden_effect AFTER INSERT ON s_content_nodes BEGIN UPDATE s_content_nodes SET body=x'01' WHERE digest<>NEW.digest; END;").unwrap();
        // 加载 INSERT 的 trigger 程序，再删除 raw schema 记录而不 bump schema_version。
        tx.prepare("INSERT INTO s_content_nodes VALUES(?1,?2,?3)")
            .unwrap()
            .finalize()
            .unwrap();
        tx.execute_batch("PRAGMA writable_schema=ON; DELETE FROM sqlite_schema WHERE type='trigger' AND name='hidden_effect'; PRAGMA writable_schema=OFF;").unwrap();
        assert_eq!(
            tx.query_row(
                "SELECT count(*) FROM sqlite_schema WHERE type='trigger'",
                [],
                |r| r.get::<_, i64>(0)
            )
            .unwrap(),
            0
        );
        let mut lease = NativeReadLease::new(&mut tx).unwrap();
        assert!(lease.insert_can_preserve);
        lease.checked_read(&a).unwrap();
        let changes = lease.tx.total_changes();
        lease.put(b, s_content::tag::BOOL_FALSE, &[]).unwrap();
        assert_eq!(
            lease.tx.total_changes() - changes,
            2,
            "隐藏已加载 trigger 确实执行"
        );
        assert!(lease.material.frames.is_empty());
        assert_eq!(
            lease.checked_read(&a).unwrap_err().code(),
            code::NODE_DIGEST
        );
        assert!(lease.poisoned);
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn native_insert_loaded_shape_and_temp_shadow_reject_preservation() {
        for schema in [
            "CREATE UNIQUE INDEX extra ON s_content_nodes(tag);",
            "CREATE INDEX extra ON s_content_nodes(body);",
            "CREATE INDEX extra ON s_content_nodes((tag+1)) WHERE tag>0;",
            "CREATE UNIQUE INDEX extra ON s_content_nodes(tag); PRAGMA main.index_list('s_content_nodes'); PRAGMA writable_schema=ON; DELETE FROM sqlite_schema WHERE name='extra'; PRAGMA writable_schema=OFF;",
            "CREATE TEMP TABLE S_CONTENT_NODES(digest BLOB PRIMARY KEY,tag INTEGER,body BLOB) WITHOUT ROWID;",
            "CREATE TEMP VIEW S_CONTENT_NODES AS SELECT digest,tag,body FROM main.s_content_nodes;",
            "CREATE TEMP TABLE S_CONTENT_META(singleton INTEGER,content_format TEXT); INSERT INTO S_CONTENT_META VALUES(1,'s-content/1');",
            "DROP TABLE s_content_nodes; CREATE TABLE s_content_nodes(digest BLOB PRIMARY KEY,tag INTEGER NOT NULL,body BLOB NOT NULL);",
            "DROP TABLE s_content_nodes; CREATE TABLE s_content_nodes(digest BLOB PRIMARY KEY,tag INTEGER NOT NULL,body BLOB NOT NULL, extra INTEGER GENERATED ALWAYS AS (tag+1) VIRTUAL) WITHOUT ROWID;",
            "DROP TABLE s_content_nodes; CREATE TABLE s_content_nodes(digest BLOB PRIMARY KEY,tag INTEGER NOT NULL,body BLOB NOT NULL, UNIQUE(tag) ON CONFLICT REPLACE) WITHOUT ROWID;",
            "CREATE TABLE parent(tag INTEGER PRIMARY KEY); DROP TABLE s_content_nodes; CREATE TABLE s_content_nodes(digest BLOB PRIMARY KEY,tag INTEGER NOT NULL REFERENCES parent(tag),body BLOB NOT NULL) WITHOUT ROWID;",
            "DROP TABLE s_content_nodes; CREATE TABLE s_content_nodes(digest BLOB COLLATE NOCASE PRIMARY KEY,tag INTEGER NOT NULL,body BLOB NOT NULL) WITHOUT ROWID;",
            "DROP TABLE s_content_nodes; CREATE VIRTUAL TABLE s_content_nodes USING fts5(digest,tag,body);",
            "DROP TABLE s_content_nodes;",
        ] {
            let mut conn = database("s-session/3");
            let mut tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            tx.execute_batch(schema).unwrap();
            let lease = NativeReadLease::new(&mut tx).unwrap();
            assert!(!lease.insert_can_preserve, "{schema}");
        }
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn native_insert_unqualified_unique_replace_keeps_old_full_clear() {
        for schema in [
            "DROP TABLE s_content_nodes; CREATE TABLE s_content_nodes(digest BLOB PRIMARY KEY,tag INTEGER NOT NULL UNIQUE ON CONFLICT REPLACE,body BLOB NOT NULL) WITHOUT ROWID;",
            "CREATE TEMP TABLE S_CONTENT_NODES(digest BLOB PRIMARY KEY,tag INTEGER NOT NULL UNIQUE ON CONFLICT REPLACE,body BLOB NOT NULL) WITHOUT ROWID;",
            "DROP TABLE s_content_nodes; CREATE TABLE s_content_nodes(digest BLOB PRIMARY KEY,tag INTEGER NOT NULL UNIQUE ON CONFLICT REPLACE,body BLOB NOT NULL) WITHOUT ROWID; PRAGMA main.index_list('s_content_nodes'); PRAGMA writable_schema=ON; UPDATE sqlite_schema SET sql='CREATE TABLE s_content_nodes(digest BLOB PRIMARY KEY,tag INTEGER NOT NULL,body BLOB NOT NULL) WITHOUT ROWID' WHERE name='s_content_nodes'; PRAGMA writable_schema=OFF;",
        ] {
            let mut conn = database("s-session/3");
            let mut tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            tx.execute_batch(schema).unwrap();
            let a = s_content::frame(s_content::tag::BYTES_CHUNK, &[1]);
            let b = s_content::frame(s_content::tag::BYTES_CHUNK, &[2]);
            TxStore::new(&tx).unwrap().put(a, s_content::tag::BYTES_CHUNK, &[1]).unwrap();
            let mut lease = NativeReadLease::new(&mut tx).unwrap();
            assert!(!lease.insert_can_preserve, "{schema}");
            lease.checked_read(&a).unwrap();
            let changes = lease.tx.total_changes();
            lease.put(b, s_content::tag::BYTES_CHUNK, &[2]).unwrap();
            assert_eq!(lease.tx.total_changes() - changes, 1, "另一个 digest 的隐式删除不计数：{schema}");
            assert!(lease.material.frames.is_empty());
            assert!(lease.checked_read(&a).unwrap().is_none(), "{schema}");
        }
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn native_insert_trigger_replace_delete_ignore_still_counts_inner_insert() {
        let mut conn = database("s-session/3");
        let mut tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        tx.execute_batch("PRAGMA recursive_triggers=ON;").unwrap();
        let a = s_content::frame(s_content::tag::BOOL_TRUE, &[]);
        let b = s_content::frame(s_content::tag::BOOL_FALSE, &[]);
        TxStore::new(&tx)
            .unwrap()
            .put(a, s_content::tag::BOOL_TRUE, &[])
            .unwrap();
        tx.execute_batch("CREATE TRIGGER stop_delete AFTER DELETE ON s_content_nodes BEGIN SELECT RAISE(IGNORE); END; CREATE TRIGGER effect AFTER INSERT ON s_content_nodes WHEN NEW.tag<>OLD_TAG_PLACEHOLDER BEGIN INSERT OR REPLACE INTO s_content_nodes SELECT digest,tag,x'01' FROM s_content_nodes WHERE digest<>NEW.digest; END;".replace("OLD_TAG_PLACEHOLDER", &s_content::tag::BOOL_TRUE.to_string()).as_str()).unwrap();
        let mut lease = NativeReadLease::new(&mut tx).unwrap();
        assert!(lease.insert_can_preserve);
        lease.checked_read(&a).unwrap();
        let before = lease.tx.total_changes();
        lease.put(b, s_content::tag::BOOL_FALSE, &[]).unwrap();
        assert_eq!(lease.tx.total_changes() - before, 2);
        assert!(lease.material.frames.is_empty());
        assert_eq!(
            lease.checked_read(&a).unwrap_err().code(),
            code::NODE_DIGEST
        );
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn native_insert_actual_constraint_and_insert_deny_errors_poison_unchanged() {
        use rusqlite::hooks::{AuthAction, Authorization};
        for deny in [false, true] {
            let mut conn = database("s-session/3");
            let mut tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            if !deny {
                tx.execute_batch("DROP TABLE s_content_nodes; CREATE TABLE s_content_nodes(digest BLOB PRIMARY KEY,tag INTEGER NOT NULL,body BLOB NOT NULL CHECK(body<>x'02')) WITHOUT ROWID;").unwrap();
            }
            let a = s_content::frame(s_content::tag::BYTES_CHUNK, &[1]);
            let b = s_content::frame(s_content::tag::BYTES_CHUNK, &[2]);
            TxStore::new(&tx)
                .unwrap()
                .put(a, s_content::tag::BYTES_CHUNK, &[1])
                .unwrap();
            let mut lease = NativeReadLease::new(&mut tx).unwrap();
            assert!(lease.insert_can_preserve);
            lease.checked_read(&a).unwrap();
            if deny {
                lease
                    .tx
                    .authorizer(Some(|ctx: rusqlite::hooks::AuthContext<'_>| {
                        if matches!(
                            ctx.action,
                            AuthAction::Insert {
                                table_name: "s_content_nodes"
                            }
                        ) {
                            Authorization::Deny
                        } else {
                            Authorization::Allow
                        }
                    }))
                    .unwrap();
            }
            // 普通 TxStore 的同一个真正 INSERT 失败先取原错误，租约必须逐字传播。
            let original = TxStore::new(lease.tx)
                .unwrap()
                .put(b, s_content::tag::BYTES_CHUNK, &[2])
                .unwrap_err();
            let sql = sql_reads_on_thread();
            let f = s_content::frame_calls_on_thread();
            let before = lease.tx.total_changes();
            let error = lease.put(b, s_content::tag::BYTES_CHUNK, &[2]).unwrap_err();
            assert_eq!(error.to_string(), original.to_string());
            assert_eq!(sql_reads_on_thread() - sql, 1);
            assert_eq!(s_content::frame_calls_on_thread() - f, 1);
            assert_eq!(lease.tx.total_changes(), before);
            assert!(lease.poisoned && lease.material.frames.is_empty());
            assert!(lease.checked_read(&a).is_err());
        }
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn native_insert_ignored_pragma_metadata_is_error_including_temp_replace_shadow() {
        use rusqlite::hooks::{AuthAction, Authorization};
        for ignored in [
            "read_uncommitted",
            "table_list",
            "table_xinfo",
            "foreign_key_list",
            "index_list",
            "index_xinfo",
        ] {
            let mut conn = database("s-session/3");
            let mut tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            tx.authorizer(Some(move |ctx: rusqlite::hooks::AuthContext<'_>| {
                if matches!(ctx.action, AuthAction::Pragma { pragma_name, .. } if pragma_name.eq_ignore_ascii_case(ignored)) {
                    Authorization::Ignore
                } else { Authorization::Allow }
            })).unwrap();
            let error = NativeReadLease::new(&mut tx).err().unwrap();
            assert_eq!(error.code(), code::SOURCE, "{ignored}");
        }
        let mut conn = database("s-session/3");
        let mut tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        tx.execute_batch("CREATE TEMP TABLE S_CONTENT_NODES(digest BLOB PRIMARY KEY,tag INTEGER NOT NULL UNIQUE ON CONFLICT REPLACE,body BLOB NOT NULL) WITHOUT ROWID;").unwrap();
        // 仅忽略 temp table_list：main 的正常结构绝不能替 TEMP 背书。
        tx.authorizer(Some(|ctx: rusqlite::hooks::AuthContext<'_>| {
            if ctx.database_name == Some("temp")
                && matches!(
                    ctx.action,
                    AuthAction::Pragma {
                        pragma_name: "table_list",
                        ..
                    }
                )
            {
                Authorization::Ignore
            } else {
                Authorization::Allow
            }
        }))
        .unwrap();
        assert_eq!(
            NativeReadLease::new(&mut tx).err().unwrap().code(),
            code::SOURCE
        );
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn native_insert_pk_replace_misread_missing_removes_only_target_proof() {
        use rusqlite::hooks::{AuthAction, Authorization};
        let mut conn = database("s-session/3");
        let mut tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        tx.execute_batch("DROP TABLE s_content_nodes; CREATE TABLE s_content_nodes(digest BLOB PRIMARY KEY ON CONFLICT REPLACE, tag INTEGER NOT NULL, body BLOB NOT NULL) WITHOUT ROWID;").unwrap();
        let a = s_content::frame(s_content::tag::BYTES_CHUNK, &[1, 2]);
        let b = s_content::frame(s_content::tag::BYTES_CHUNK, &[3]);
        let mut store = TxStore::new(&tx).unwrap();
        store.put(a, s_content::tag::BYTES_CHUNK, &[1, 2]).unwrap();
        store.put(b, s_content::tag::BYTES_CHUNK, &[3]).unwrap();
        drop(store);
        let mut lease = NativeReadLease::new(&mut tx).unwrap();
        assert!(lease.insert_can_preserve);
        lease.checked_read(&a).unwrap();
        lease.checked_read(&b).unwrap();
        assert_eq!(lease.material.retained_capacity, 3);
        lease
            .tx
            .authorizer(Some(|ctx: rusqlite::hooks::AuthContext<'_>| {
                if matches!(
                    ctx.action,
                    AuthAction::Read {
                        table_name: "s_content_nodes",
                        column_name: "digest"
                    }
                ) {
                    Authorization::Ignore
                } else {
                    Authorization::Allow
                }
            }))
            .unwrap();
        let changes = lease.tx.total_changes();
        lease.put(b, s_content::tag::BYTES_CHUNK, &[3]).unwrap();
        assert_eq!(
            lease.tx.total_changes() - changes,
            1,
            "REPLACE 删除不入计数"
        );
        assert!(lease.material.frames.contains_key(&a));
        assert!(!lease.material.frames.contains_key(&b));
        assert_eq!(lease.material.retained_capacity, 2);
        lease
            .tx
            .authorizer(None::<fn(rusqlite::hooks::AuthContext<'_>) -> Authorization>)
            .unwrap();
        let sql = sql_reads_on_thread();
        let f = s_content::frame_calls_on_thread();
        lease.checked_read(&b).unwrap();
        assert_eq!(sql_reads_on_thread() - sql, 1);
        assert_eq!(s_content::frame_calls_on_thread() - f, 1);
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn native_insert_counter_witness_rejects_every_unproven_effect() {
        for (before, after, direct, expected) in [
            (7, 8, 1, true),
            (7, 7, 1, false),
            (7, 9, 1, false),
            (7, 8, 0, false),
            (7, 8, 2, false),
            (8, 7, 1, false),
            (u64::MAX, 0, 1, false),
        ] {
            assert_eq!(native_insert_only_target(before, after, direct), expected);
        }
    }

    #[cfg(feature = "s_incremental")]
    #[test]
    fn native_read_lease_put_trigger_errors_and_poison_do_not_repair() {
        let mut conn = database("s-session/3");
        let mut tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let a = s_content::frame(s_content::tag::BOOL_TRUE, &[]);
        let b = s_content::frame(s_content::tag::BOOL_FALSE, &[]);
        TxStore::new(&tx)
            .unwrap()
            .put(a, s_content::tag::BOOL_TRUE, &[])
            .unwrap();
        tx.execute_batch(&format!("CREATE TRIGGER lease_corrupt AFTER INSERT ON s_content_nodes BEGIN UPDATE s_content_nodes SET body=x'01' WHERE digest=x'{}'; END;",&s_content::root_string(&a)[4..])).unwrap();
        let mut lease = NativeReadLease::new(&mut tx).unwrap();
        lease.checked_read(&a).unwrap();
        assert!(!lease.material.frames.is_empty());
        lease.put(b, s_content::tag::BOOL_FALSE, &[]).unwrap();
        assert!(lease.material.frames.is_empty());
        assert_eq!(
            lease.checked_read(&a).unwrap_err().code(),
            code::NODE_DIGEST
        );
        assert!(lease.poisoned && lease.material.frames.is_empty());
        let before = sql_reads_on_thread();
        assert!(lease.checked_read(&b).is_err());
        assert!(lease.put(b, s_content::tag::BOOL_FALSE, &[]).is_err());
        assert_eq!(sql_reads_on_thread(), before);
        drop(lease);
        tx.execute_batch("DROP TRIGGER lease_corrupt;CREATE TRIGGER lease_deny BEFORE INSERT ON s_content_nodes BEGIN SELECT RAISE(ABORT,'actual-insert-denied');END;").unwrap();
        let mut lease = NativeReadLease::new(&mut tx).unwrap();
        lease.checked_read(&b).unwrap();
        let c = s_content::frame(s_content::tag::NULL, &[]);
        assert!(lease
            .put(c, s_content::tag::NULL, &[])
            .unwrap_err()
            .to_string()
            .contains("actual-insert-denied"));
        assert!(lease.poisoned && lease.material.frames.is_empty());
        drop(lease);
        let mut lease = NativeReadLease::new(&mut tx).unwrap();
        lease.checked_read(&b).unwrap();
        let before = sql_reads_on_thread();
        let f = s_content::frame_calls_on_thread();
        assert!(lease.put(b, s_content::tag::BOOL_TRUE, &[]).is_err());
        assert_eq!(sql_reads_on_thread(), before, "摘要不符先于 SQL 拒绝");
        assert_eq!(s_content::frame_calls_on_thread() - f, 1);
        assert!(lease.poisoned && lease.material.frames.is_empty());
        drop(lease);
        let mut lease = NativeReadLease::new(&mut tx).unwrap();
        lease.checked_read(&b).unwrap();
        let before = sql_reads_on_thread();
        let f = s_content::frame_calls_on_thread();
        // A 被真实 INSERT 触发器改坏；提交合法原件也须冷读旧行并拒绝，不能修复。
        assert_eq!(
            lease
                .put(a, s_content::tag::BOOL_TRUE, &[])
                .unwrap_err()
                .code(),
            code::NODE_DIGEST
        );
        assert_eq!(sql_reads_on_thread() - before, 1);
        assert_eq!(s_content::frame_calls_on_thread() - f, 2);
        assert!(lease.poisoned && lease.material.frames.is_empty());
        let before = sql_reads_on_thread();
        assert!(lease.checked_read(&b).is_err());
        assert!(lease.put(b, s_content::tag::BOOL_FALSE, &[]).is_err());
        assert_eq!(sql_reads_on_thread(), before);
        drop(lease);
        assert_eq!(
            tx.query_row(
                "SELECT body FROM s_content_nodes WHERE digest=?1",
                params![&a[..]],
                |r| r.get::<_, Vec<u8>>(0),
            )
            .unwrap(),
            vec![1],
            "拒绝同摘要坏原件后旧节点原样保留"
        );
    }
    #[cfg(feature = "s_incremental")]
    #[test]
    fn native_read_lease_isolation_activity_and_actual_interrupt() {
        let mut conn = database("s-session/3");
        conn.execute_batch("PRAGMA read_uncommitted=1").unwrap();
        let mut tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        assert!(NativeReadLease::new(&mut tx)
            .err()
            .unwrap()
            .to_string()
            .contains("read_uncommitted=0"));
        assert_eq!(
            tx.query_row("PRAGMA read_uncommitted", [], |r| r.get::<_, i64>(0))
                .unwrap(),
            1,
            "constructor must not rewrite isolation"
        );
        tx.rollback().unwrap();
        conn.execute_batch("PRAGMA read_uncommitted=0").unwrap();
        let mut tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let a = s_content::frame(s_content::tag::BOOL_TRUE, &[]);
        TxStore::new(&tx)
            .unwrap()
            .put(a, s_content::tag::BOOL_TRUE, &[])
            .unwrap();
        for put in [false, true] {
            let mut lease = NativeReadLease::new(&mut tx).unwrap();
            lease.checked_read(&a).unwrap();
            // Test-only private access installs a failing hook; the production lease exposes none.
            lease.tx.progress_handler(1, Some(|| true)).unwrap();
            let before = sql_reads_on_thread();
            let f = s_content::frame_calls_on_thread();
            let error = if put {
                lease.put(a, s_content::tag::BOOL_TRUE, &[]).unwrap_err()
            } else {
                lease.checked_read(&[0; 32]).unwrap_err()
            };
            assert_eq!(error.code(), code::SOURCE);
            assert_eq!(sql_reads_on_thread() - before, 1);
            assert_eq!(s_content::frame_calls_on_thread() - f, u64::from(put));
            assert!(lease.poisoned && lease.material.frames.is_empty());
            lease.tx.progress_handler(0, None::<fn() -> bool>).unwrap();
            let before = sql_reads_on_thread();
            assert!(lease.checked_read(&a).is_err());
            assert!(lease.put(a, s_content::tag::BOOL_TRUE, &[]).is_err());
            assert_eq!(sql_reads_on_thread(), before);
        }
        fn deny(_: rusqlite::hooks::AuthContext<'_>) -> rusqlite::hooks::Authorization {
            rusqlite::hooks::Authorization::Deny
        }
        for put in [false, true] {
            let mut lease = NativeReadLease::new(&mut tx).unwrap();
            lease.checked_read(&a).unwrap();
            lease.tx.authorizer(Some(deny)).unwrap();
            let before = sql_reads_on_thread();
            let f = s_content::frame_calls_on_thread();
            let error = if put {
                lease.put(a, s_content::tag::BOOL_TRUE, &[]).unwrap_err()
            } else {
                lease.checked_read(&[0; 32]).unwrap_err()
            };
            assert_eq!(error.code(), code::SOURCE);
            assert_eq!(sql_reads_on_thread() - before, 1);
            assert_eq!(s_content::frame_calls_on_thread() - f, u64::from(put));
            assert!(lease.poisoned && lease.material.frames.is_empty());
            lease
                .tx
                .authorizer(
                    None::<fn(rusqlite::hooks::AuthContext<'_>) -> rusqlite::hooks::Authorization>,
                )
                .unwrap();
            let before = sql_reads_on_thread();
            assert!(lease.checked_read(&a).is_err());
            assert!(lease.put(a, s_content::tag::BOOL_TRUE, &[]).is_err());
            assert_eq!(sql_reads_on_thread(), before);
        }
        tx.execute_batch("ROLLBACK").unwrap();
        assert!(NativeReadLease::new(&mut tx)
            .err()
            .unwrap()
            .to_string()
            .contains("活动事务"));
    }
    #[cfg(feature = "s_incremental")]
    #[test]
    fn native_read_lease_wal_snapshot_and_upgrade_failure() {
        let path = std::env::temp_dir().join(format!(
            "s1394-lease-wal-{}-{}.sqlite",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let mut conn = Connection::open(&path).unwrap();
        conn.execute_batch("PRAGMA journal_mode=WAL;PRAGMA read_uncommitted=0;")
            .unwrap();
        conn.execute_batch(super::super::v2::SCHEMA_V2).unwrap();
        conn.execute(
            "INSERT INTO s_protocol_meta VALUES(1,'s-session/3','1','test-clock','{}',1,'accept')",
            [],
        )
        .unwrap();
        let setup = conn.transaction().unwrap();
        init_schema(&setup).unwrap();
        let a = s_content::frame(s_content::tag::BOOL_TRUE, &[]);
        TxStore::new(&setup)
            .unwrap()
            .put(a, s_content::tag::BOOL_TRUE, &[])
            .unwrap();
        setup.commit().unwrap();
        let mut tx = conn.transaction().unwrap();
        let mut lease = NativeReadLease::new(&mut tx).unwrap();
        lease.checked_read(&a).unwrap();
        let external = Connection::open(&path).unwrap();
        external
            .execute(
                "DELETE FROM s_content_nodes WHERE digest=?1",
                params![&a[..]],
            )
            .unwrap();
        assert!(lease.checked_read(&a).unwrap().is_some());
        // Force a real SQL read of the same snapshot, not only the cached result.
        lease.clear();
        assert!(lease.checked_read(&a).unwrap().is_some());
        let b = s_content::frame(s_content::tag::BOOL_FALSE, &[]);
        assert!(lease.put(b, s_content::tag::BOOL_FALSE, &[]).is_err());
        assert!(lease.poisoned && lease.material.frames.is_empty());
        drop(lease);
        tx.rollback().unwrap();
        let tx = conn.transaction().unwrap();
        assert!(TxStore::new(&tx)
            .unwrap()
            .checked_read(&a)
            .unwrap()
            .is_none());
        tx.rollback().unwrap();
        drop(external);
        drop(conn);
        for suffix in ["", "-wal", "-shm"] {
            let _ = std::fs::remove_file(format!("{}{suffix}", path.display()));
        }
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn content_store_roundtrip_uses_same_transaction_and_survives_commit() {
        let mut conn = database("s-session/3");
        let built = {
            let tx = conn.transaction().unwrap();
            init_schema(&tx).unwrap();
            let mut store = TxStore::new(&tx).unwrap();
            let built = s_content::write_value(
                &mut store,
                &s_content::Value::Array(vec![
                    s_content::Value::String("完整证据".into()),
                    s_content::Value::Number(s_content::NumberToken::parse("1.0").unwrap()),
                ]),
            )
            .unwrap();
            s_content::verify(&mut store, &built.content_ref()).unwrap();
            tx.commit().unwrap();
            built
        };
        let tx = conn.transaction().unwrap();
        let mut reader = ReadStore::new(&tx).unwrap();
        let mut rendered = Vec::new();
        s_content::render_canonical(&mut reader, &built.content_ref(), &mut rendered).unwrap();
        assert_eq!(rendered, "[\"完整证据\",1.0]".as_bytes());
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn content_store_rollback_does_not_leave_an_imported_node() {
        let mut conn = database("s-session/3");
        let tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        tx.commit().unwrap();
        let digest = {
            let tx = conn.transaction().unwrap();
            let mut store = TxStore::new(&tx).unwrap();
            let built = s_content::write_value(&mut store, &s_content::Value::Bool(true)).unwrap();
            assert!(matches!(
                store.read(&built.digest).unwrap(),
                NodeRead::Found { .. }
            ));
            tx.rollback().unwrap();
            built.digest
        };
        let tx = conn.transaction().unwrap();
        assert!(matches!(
            ReadStore::new(&tx).unwrap().read(&digest).unwrap(),
            NodeRead::Missing
        ));
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn content_domain_and_format_borrow_text_keep_missing_null_type_and_order_rejections() {
        let conn = Connection::open_in_memory().unwrap();
        conn.execute_batch("CREATE TABLE s_protocol_meta(singleton INTEGER,protocol_revision); CREATE TABLE s_content_meta(singleton INTEGER,content_format);").unwrap();
        let missing = ensure_format(&conn).unwrap_err();
        assert_eq!(missing.code(), code::FORMAT);
        assert!(missing.detail().contains("s-session/3"));
        conn.execute("INSERT INTO s_protocol_meta VALUES(1,'s-session/3')", [])
            .unwrap();
        let missing = ensure_format(&conn).unwrap_err();
        assert_eq!(missing.code(), code::FORMAT);
        assert!(missing.detail().contains("格式登记"));
        conn.execute(
            "INSERT INTO s_content_meta VALUES(1,?1)",
            params![s_content::CONTENT_FORMAT],
        )
        .unwrap();
        ensure_format(&conn).unwrap();
        for value in ["NULL", "7", "x'00'", "CAST(x'ff' AS TEXT)"] {
            conn.execute_batch(&format!(
                "UPDATE s_protocol_meta SET protocol_revision={value}"
            ))
            .unwrap();
            let old = conn
                .query_row(
                    "SELECT protocol_revision FROM s_protocol_meta WHERE singleton=1",
                    [],
                    |r| r.get::<_, String>(0),
                )
                .unwrap_err();
            let rejected = ensure_format(&conn).unwrap_err();
            assert_eq!(rejected.to_string(), storage_error(old).to_string());
            assert_eq!(rejected.code(), code::SOURCE);
        }
        conn.execute(
            "UPDATE s_protocol_meta SET protocol_revision='s-session/3'",
            [],
        )
        .unwrap();
        for value in ["NULL", "7", "x'00'", "CAST(x'ff' AS TEXT)"] {
            conn.execute_batch(&format!("UPDATE s_content_meta SET content_format={value}"))
                .unwrap();
            let old = conn
                .query_row(
                    "SELECT content_format FROM s_content_meta WHERE singleton=1",
                    [],
                    |r| r.get::<_, String>(0),
                )
                .unwrap_err();
            let rejected = ensure_format(&conn).unwrap_err();
            assert_eq!(rejected.to_string(), storage_error(old).to_string());
            assert_eq!(rejected.code(), code::SOURCE);
        }
        conn.execute(
            "UPDATE s_content_meta SET content_format=?1",
            params![s_content::CONTENT_FORMAT],
        )
        .unwrap();
        ensure_format(&conn).unwrap();
        conn.execute(
            "UPDATE s_protocol_meta SET protocol_revision='s-session/2'",
            [],
        )
        .unwrap();
        let wrong = ensure_format(&conn).unwrap_err();
        assert_eq!(wrong.code(), code::FORMAT);
        assert!(wrong.detail().contains("s-session/3"));
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn content_store_refuses_legacy_domain_and_does_not_create_tables() {
        let mut conn = database("s-session/2");
        let tx = conn.transaction().unwrap();
        assert_eq!(init_schema(&tx).unwrap_err().code(), code::FORMAT);
        let count: i64 = tx
            .query_row(
                "SELECT count(*) FROM sqlite_master WHERE name LIKE 's_content_%'",
                [],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(count, 0);
        tx.rollback().unwrap();
        let tx = conn.transaction().unwrap();
        assert!(ReadStore::new(&tx).is_err());
    }

    #[cfg(not(feature = "s_native_delta_subset_testonly"))]
    #[test]
    fn content_store_rejects_forged_write_and_corrupt_existing_bytes() {
        let mut conn = database("s-session/3");
        let tx = conn.transaction().unwrap();
        init_schema(&tx).unwrap();
        let mut store = TxStore::new(&tx).unwrap();
        let digest = s_content::frame(s_content::tag::BOOL_TRUE, &[]);
        assert_eq!(
            store
                .put(digest, s_content::tag::BOOL_FALSE, &[])
                .unwrap_err()
                .code(),
            code::NODE_DIGEST
        );
        assert!(matches!(store.read(&digest).unwrap(), NodeRead::Missing));
        store.put(digest, s_content::tag::BOOL_TRUE, &[]).unwrap();
        store.put(digest, s_content::tag::BOOL_TRUE, &[]).unwrap();
        tx.execute(
            "UPDATE s_content_nodes SET body=x'01' WHERE digest=?1",
            params![&digest[..]],
        )
        .unwrap();
        assert_eq!(store.read(&digest).unwrap_err().code(), code::NODE_DIGEST);
        assert_eq!(
            store
                .put(digest, s_content::tag::BOOL_TRUE, &[])
                .unwrap_err()
                .code(),
            code::NODE_DIGEST
        );
        let body: Vec<u8> = tx
            .query_row(
                "SELECT body FROM s_content_nodes WHERE digest=?1",
                params![&digest[..]],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(body, [1], "不得覆盖坏原件假装修复成功");
    }
}

/// #1394：显式 Native TestOnly 当前事务捕获；普通容器，不附资源额度或生产资格。
#[cfg(test)]
pub(crate) fn capture_for_prototype(
    tx: &Transaction<'_>,
) -> Result<s_content::AuditCapture, CodecError> {
    capture_for_request_prototype(tx).map(|(capture, _)| capture)
}

/// #1394 Native：digest只复制到栈上32字节；非BLOB仍调用原Vec解码取得原类型错误。
/// 不提前读取tag/body，摘要长度仍先于标签域与正文错误。
#[cfg(any(test, feature = "s_incremental"))]
fn request_capture_digest(row: &rusqlite::Row<'_>) -> Result<NodeDigest, CodecError> {
    #[cfg(feature = "s_incremental")]
    {
        match row.get_ref(0).map_err(storage_error)? {
            rusqlite::types::ValueRef::Blob(bytes) => {
                let digest = bytes
                    .try_into()
                    .map_err(|_| storage_error("捕获摘要长度"))?;
                #[cfg(test)]
                PROTOTYPE_CAPTURE_WORK.with(|work| {
                    work.borrow_mut().digest_blob_borrows += 1;
                });
                Ok(digest)
            }
            _ => {
                // 保持rusqlite的列索引、列名、storage class和原InvalidColumnType。
                #[cfg(test)]
                PROTOTYPE_CAPTURE_WORK.with(|work| {
                    work.borrow_mut().digest_vec_decode_calls += 1;
                });
                let digest: Vec<u8> = row.get(0).map_err(storage_error)?;
                digest.try_into().map_err(|_| storage_error("捕获摘要长度"))
            }
        }
    }
    #[cfg(not(feature = "s_incremental"))]
    {
        #[cfg(test)]
        PROTOTYPE_CAPTURE_WORK.with(|work| {
            work.borrow_mut().digest_vec_decode_calls += 1;
        });
        let digest: Vec<u8> = row.get(0).map_err(storage_error)?;
        digest.try_into().map_err(|_| storage_error("捕获摘要长度"))
    }
}

/// 请求独占的去重容器；容量不是额度，也不是可跨请求复用的审计结论。
#[cfg(feature = "s_incremental")]
#[derive(Default)]
pub(crate) struct OriginalScanScratch {
    seen: std::collections::HashSet<NodeDigest>,
    permit: Option<NativeReservation>,
    #[cfg(test)]
    capacity_growths: u64,
}
#[cfg(feature = "s_incremental")]
impl OriginalScanScratch {
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "#1608：scratch 容量测量出口，经 v3 request_audit 只由测试读取"
        )
    )]
    pub(crate) fn capacity_nodes(&self) -> usize {
        self.seen.capacity()
    }
    #[cfg(test)]
    pub(crate) fn capacity_growths(&self) -> u64 {
        self.capacity_growths
    }
    fn begin(&mut self) {
        // 即使上次扫描在读错处返回，下一次也从空集合重读全部当前SQL行。
        self.seen.clear();
    }
    fn insert_admitted(
        &mut self,
        digest: NodeDigest,
        work: Option<&WorkScope>,
    ) -> Result<bool, CodecError> {
        let Some(work) = work else {
            return Ok(self.insert(digest));
        };
        work.check_current()?;
        if self
            .permit
            .as_ref()
            .is_some_and(|permit| !permit.belongs_to_parent(work))
            || (self.permit.is_none() && self.seen.capacity() != 0)
        {
            return Err(work.reject(s_content::capture_allocation::scratch::ScratchFailure::Ledger));
        }
        if self.seen.contains(&digest) {
            return Ok(false);
        }
        #[cfg(test)]
        let before = self.seen.capacity();
        let bytes = NativeAdmission(Some(work))
            .native_hash_bytes::<NodeDigest, ()>(self.seen.len(), self.seen.capacity())?;
        if bytes > 0 {
            let permit = work.reserve_native(bytes)?;
            self.seen.try_reserve(1).map_err(|_| {
                work.reject(s_content::capture_allocation::scratch::ScratchFailure::Allocation)
            })?;
            self.permit = Some(permit);
        }
        let first = self.seen.insert(digest);
        #[cfg(test)]
        if self.seen.capacity() > before {
            self.capacity_growths += 1;
        }
        Ok(first)
    }
    fn insert(&mut self, digest: NodeDigest) -> bool {
        #[cfg(test)]
        let before = self.seen.capacity();
        let first = self.seen.insert(digest);
        #[cfg(test)]
        if self.seen.capacity() > before {
            self.capacity_growths += 1;
        }
        first
    }
}

/// Native cold entry: checked borrowed SQL bodies are copied only after parent admission.
#[cfg(all(test, feature = "s_incremental"))]
pub(crate) fn capture_for_request_prototype_admitted(
    tx: &Transaction<'_>,
    work: Option<&WorkScope>,
) -> Result<(s_content::AuditCapture, usize), CodecError> {
    capture_for_request_prototype_admitted_measured(tx, work, None)
}
#[cfg(feature = "s_incremental")]
pub(crate) fn capture_for_request_prototype_admitted_measured(
    tx: &Transaction<'_>,
    work: Option<&WorkScope>,
    observer: Option<&dyn s_content::CaptureReadObserver>,
) -> Result<(s_content::AuditCapture, usize), CodecError> {
    if work.is_none() {
        return capture_for_request_prototype_measured(tx, observer);
    }
    capture_originals_admitted(tx, None, work, observer).map(|(capture, count, _)| (capture, count))
}
#[cfg(all(test, feature = "s_incremental"))]
pub(crate) fn capture_with_original_subset_for_source_cache_admitted(
    tx: &Transaction<'_>,
    prior: Option<(&s_content::AuditCapture, usize)>,
    work: Option<&WorkScope>,
) -> Result<(s_content::AuditCapture, usize, bool), CodecError> {
    capture_with_original_subset_for_source_cache_admitted_measured(tx, prior, work, None)
}
#[cfg(feature = "s_incremental")]
pub(crate) fn capture_with_original_subset_for_source_cache_admitted_measured(
    tx: &Transaction<'_>,
    prior: Option<(&s_content::AuditCapture, usize)>,
    work: Option<&WorkScope>,
    observer: Option<&dyn s_content::CaptureReadObserver>,
) -> Result<(s_content::AuditCapture, usize, bool), CodecError> {
    if work.is_none() {
        return capture_with_original_subset_for_source_cache_measured(tx, prior, observer);
    }
    capture_originals_admitted(tx, prior, work, observer)
}
#[cfg(feature = "s_incremental")]
fn scan_request_nodes_checked(
    tx: &Transaction<'_>,
    observer: Option<&dyn s_content::CaptureReadObserver>,
    mut visit: impl FnMut(NodeDigest, u8, &[u8]) -> Result<(), CodecError>,
) -> Result<(), CodecError> {
    let mut stmt = newchan_rust::sqlite_checked::CheckedStatement::prepare(
        tx,
        c"SELECT digest,tag,body FROM s_content_nodes",
    )
    .map_err(storage_error)?;
    while let Some(mut row) = stmt.next().map_err(storage_error)? {
        if let Some(observer) = observer {
            observer.before_read()?;
        }
        let digest: NodeDigest = row
            .blob(0)
            .map_err(storage_error)?
            .try_into()
            .map_err(|_| storage_error("捕获摘要长度"))?;
        #[cfg(test)]
        PROTOTYPE_CAPTURE_WORK.with(|work| work.borrow_mut().digest_blob_borrows += 1);
        let tag = u8::try_from(row.integer(1).map_err(storage_error)?)
            .map_err(|_| storage_error("捕获标签域"))?;
        let body = row.blob(2).map_err(storage_error)?;
        if let Some(observer) = observer {
            observer.prepare_node()?;
        }
        #[cfg(test)]
        record_prototype_row(body.len());
        visit(digest, tag, body)?;
    }
    stmt.finalize().map_err(storage_error)
}
#[cfg(feature = "s_incremental")]
fn capture_originals_admitted(
    tx: &Transaction<'_>,
    prior: Option<(&s_content::AuditCapture, usize)>,
    work: Option<&WorkScope>,
    observer: Option<&dyn s_content::CaptureReadObserver>,
) -> Result<(s_content::AuditCapture, usize, bool), CodecError> {
    ensure_format(tx)?;
    #[cfg(test)]
    PROTOTYPE_CAPTURE_WORK.with(|work| {
        let mut work = work.borrow_mut();
        work.capture_builds += 1;
        work.node_scans += 1;
        work.rebind_scans += u64::from(prior.is_some());
    });
    // Locals drop in reverse order: nodes first, whole-tree permit afterwards.
    let mut tree_permit = s_content::CodecVec::default();
    let mut body_permits = s_content::CodecVec::default();
    let mut nodes = s_content::MemoryNodes::new();
    let mut scratch = OriginalScanScratch::default();
    let mut matched = 0usize;
    let mut same = prior.is_some();
    scan_request_nodes_checked(tx, observer, |digest, tag, bytes| {
        let unique = scratch.insert_admitted(digest, work)?;
        same &= unique;
        if let Some((capture, _)) = prior {
            if let Some((old_tag, old_body)) = capture.original(&digest) {
                matched += usize::from(unique);
                same &= old_tag == tag && old_body == bytes;
            }
        }
        let next = nodes
            .len()
            .checked_add(usize::from(unique))
            .ok_or_else(|| NativeAdmission(work).native_overflow())?;
        let next_permit = if next > nodes.len() {
            if let Some(work) = work {
                tree_permit.try_reserve_native(work, 1)?;
                // 每个新条目在插入前追加一整节点许可：BTree 每个节点至少含一键，
                // 累计许可恒覆盖 tree_slots(len) 线性上界（与原整树单票同额），不按深度重复计费。
                let bytes = crate::v3::audit_retention::tree_slots::<NodeDigest, (u8, Vec<u8>)>(1);
                Some(work.reserve_native(bytes)?)
            } else {
                None
            }
        } else {
            None
        };
        NativeAdmission(work).native_codec_room(&mut body_permits, 1)?;
        let source_bytes = bytes
            .len()
            .checked_add(97)
            .ok_or_else(|| NativeAdmission(work).native_overflow())?;
        // #1488 P2-A：来源只登记合同额，父账物理只由正文块许可计一次。
        let source_claim = work.map(|_| source_bytes);
        let (body, body_permit) = native_body_reserved(work, bytes)?;
        nodes.insert_unchecked(digest, tag, body);
        if !unique {
            if let Some(index) = body_permits.iter().position(|(old, _, _)| old == &digest) {
                drop(body_permits.remove(index));
            }
        }
        body_permits.try_push((digest, body_permit, source_claim))?;
        if let Some(permit) = next_permit {
            tree_permit.try_push(permit)?;
        }
        Ok(())
    })?;
    same &= prior.is_some_and(|(_, count)| matched == count);
    let count = nodes.len();
    let capture =
        s_content::AuditCapture::new(nodes).with_original_fees(tree_permit, body_permits)?;
    Ok((capture, count, same))
}
#[cfg(feature = "s_incremental")]
#[allow(dead_code, reason = "#1527：保留原无计量入口，measured 入口共用原核")]
pub(crate) fn current_originals_equal_for_request_with_scratch_admitted(
    tx: &Transaction<'_>,
    capture: &s_content::AuditCapture,
    expected_nodes: usize,
    scratch: &mut OriginalScanScratch,
    work: Option<&WorkScope>,
) -> Result<bool, CodecError> {
    current_originals_equal_for_request_with_scratch_admitted_measured(
        tx,
        capture,
        expected_nodes,
        scratch,
        work,
        None,
    )
}
#[cfg(feature = "s_incremental")]
pub(crate) fn current_originals_equal_for_request_with_scratch_admitted_measured(
    tx: &Transaction<'_>,
    capture: &s_content::AuditCapture,
    expected_nodes: usize,
    scratch: &mut OriginalScanScratch,
    work: Option<&WorkScope>,
    observer: Option<&dyn s_content::CaptureReadObserver>,
) -> Result<bool, CodecError> {
    if work.is_none() {
        return current_originals_equal_for_request_with_scratch_measured(
            tx,
            capture,
            expected_nodes,
            scratch,
            observer,
        );
    }
    scratch.begin();
    ensure_format(tx)?;
    #[cfg(test)]
    PROTOTYPE_CAPTURE_WORK.with(|work| {
        let mut work = work.borrow_mut();
        work.node_scans += 1;
        work.rebind_scans += 1;
    });
    let mut equal = true;
    scan_request_nodes_checked(tx, observer, |digest, tag, body| {
        let first = scratch.insert_admitted(digest, work)?;
        equal &= first
            && capture
                .original(&digest)
                .is_some_and(|(old_tag, old)| old_tag == tag && old == body);
        Ok(())
    })?;
    Ok(equal && scratch.seen.len() == expected_nodes)
}

/// 计数取自刚构建的完整原件集合，只供私有Native请求slot核对覆盖；不增加capture字段。
#[cfg(test)]
pub(crate) fn capture_for_request_prototype(
    tx: &Transaction<'_>,
) -> Result<(s_content::AuditCapture, usize), CodecError> {
    capture_for_request_prototype_measured(tx, None)
}
#[cfg(any(test, feature = "s_incremental"))]
pub(crate) fn capture_for_request_prototype_measured(
    tx: &Transaction<'_>,
    observer: Option<&dyn s_content::CaptureReadObserver>,
) -> Result<(s_content::AuditCapture, usize), CodecError> {
    ensure_format(tx)?;
    #[cfg(test)]
    PROTOTYPE_CAPTURE_WORK.with(|work| {
        let mut work = work.borrow_mut();
        work.capture_builds += 1;
        work.node_scans += 1;
    });
    let mut nodes = std::collections::HashMap::new();
    let mut stmt = tx
        .prepare("SELECT digest,tag,body FROM s_content_nodes")
        .map_err(storage_error)?;
    let mut rows = stmt.query([]).map_err(storage_error)?;
    while let Some(r) = rows.next().map_err(storage_error)? {
        if let Some(observer) = observer {
            observer.before_read()?;
        }
        let d = request_capture_digest(r)?;
        let t: i64 = r.get(1).map_err(storage_error)?;
        let t: u8 = t.try_into().map_err(|_| storage_error("捕获标签域"))?;
        let body: Vec<u8> = r.get(2).map_err(storage_error)?;
        if let Some(observer) = observer {
            observer.prepare_node()?;
        }
        #[cfg(test)]
        record_prototype_row(body.len());
        nodes.insert(d, (t, body));
    }
    let count = nodes.len();
    Ok((s_content::AuditCapture::from_hash_nodes(nodes), count))
}

/// 原SQL全扫描、原解码次序、原始digest/tag/body逐字节绑定；不创建第二份body owner。
/// 普通材料变化仍读到末尾，不能吞掉后行的SQL/type错误；只有完整扫描成功才能失去复用资格。
#[cfg(all(test, feature = "s_incremental"))]
pub(crate) fn current_originals_equal_for_request(
    tx: &Transaction<'_>,
    capture: &s_content::AuditCapture,
    expected_nodes: usize,
) -> Result<bool, CodecError> {
    // 既有测试/独立调用者保留兼容入口；请求主路径使用独占scratch入口。
    let mut scratch = OriginalScanScratch::default();
    current_originals_equal_for_request_with_scratch(tx, capture, expected_nodes, &mut scratch)
}

#[cfg(all(test, feature = "s_incremental"))]
pub(crate) fn current_originals_equal_for_request_with_scratch(
    tx: &Transaction<'_>,
    capture: &s_content::AuditCapture,
    expected_nodes: usize,
    scratch: &mut OriginalScanScratch,
) -> Result<bool, CodecError> {
    current_originals_equal_for_request_with_scratch_measured(
        tx,
        capture,
        expected_nodes,
        scratch,
        None,
    )
}
#[cfg(feature = "s_incremental")]
pub(crate) fn current_originals_equal_for_request_with_scratch_measured(
    tx: &Transaction<'_>,
    capture: &s_content::AuditCapture,
    expected_nodes: usize,
    scratch: &mut OriginalScanScratch,
    observer: Option<&dyn s_content::CaptureReadObserver>,
) -> Result<bool, CodecError> {
    scratch.begin();
    ensure_format(tx)?;
    #[cfg(test)]
    PROTOTYPE_CAPTURE_WORK.with(|work| {
        let mut work = work.borrow_mut();
        work.node_scans += 1;
        work.rebind_scans += 1;
    });
    let mut stmt = tx
        .prepare("SELECT digest,tag,body FROM s_content_nodes")
        .map_err(storage_error)?;
    let mut rows = stmt.query([]).map_err(storage_error)?;
    let mut equal = true;
    while let Some(r) = rows.next().map_err(storage_error)? {
        if let Some(observer) = observer {
            observer.before_read()?;
        }
        let d = request_capture_digest(r)?;
        let t: i64 = r.get(1).map_err(storage_error)?;
        let t: u8 = t.try_into().map_err(|_| storage_error("捕获标签域"))?;
        let body = match r.get_ref(2).map_err(storage_error)? {
            rusqlite::types::ValueRef::Blob(body) => body,
            _ => {
                // 非BLOB仍走原Vec解码取得完全相同的InvalidColumnType，不改变NULL/TEXT等错误。
                let _: Vec<u8> = r.get(2).map_err(storage_error)?;
                unreachable!("Vec<u8>只接受BLOB")
            }
        };
        if let Some(observer) = observer {
            observer.prepare_node()?;
        }
        #[cfg(test)]
        record_prototype_row(body.len());
        // 必须去重；仅count+lookup会接受重复旧digest替代遗漏旧digest的坏schema。
        let first = scratch.insert(d);
        let same = capture
            .original(&d)
            .is_some_and(|(tag, original)| tag == t && original == body);
        equal &= first && same;
    }
    Ok(equal && scratch.seen.len() == expected_nodes)
}

/// #1394 隔离测试：本次完整捕获同时逐tuple绑定旧原件超集，允许正常新增节点。
/// 不把旧memo移入新捕获；任何行的SQL/type错误均直接返回，包括已发现mismatch之后。
#[cfg(all(test, feature = "s_incremental"))]
pub(crate) fn capture_with_original_subset_for_source_cache(
    tx: &Transaction<'_>,
    prior: Option<(&s_content::AuditCapture, usize)>,
) -> Result<(s_content::AuditCapture, usize, bool), CodecError> {
    capture_with_original_subset_for_source_cache_measured(tx, prior, None)
}
#[cfg(feature = "s_incremental")]
pub(crate) fn capture_with_original_subset_for_source_cache_measured(
    tx: &Transaction<'_>,
    prior: Option<(&s_content::AuditCapture, usize)>,
    observer: Option<&dyn s_content::CaptureReadObserver>,
) -> Result<(s_content::AuditCapture, usize, bool), CodecError> {
    ensure_format(tx)?;
    #[cfg(test)]
    PROTOTYPE_CAPTURE_WORK.with(|work| {
        let mut work = work.borrow_mut();
        work.capture_builds += 1;
        work.node_scans += 1;
        work.rebind_scans += u64::from(prior.is_some());
    });
    let mut nodes = std::collections::HashMap::new();
    let mut matched = 0usize;
    let mut same = prior.is_some();
    let mut stmt = tx
        .prepare("SELECT digest,tag,body FROM s_content_nodes")
        .map_err(storage_error)?;
    let mut rows = stmt.query([]).map_err(storage_error)?;
    while let Some(row) = rows.next().map_err(storage_error)? {
        if let Some(observer) = observer {
            observer.before_read()?;
        }
        let digest = request_capture_digest(row)?;
        let tag: i64 = row.get(1).map_err(storage_error)?;
        let tag: u8 = tag.try_into().map_err(|_| storage_error("捕获标签域"))?;
        let body: Vec<u8> = row.get(2).map_err(storage_error)?;
        if let Some(observer) = observer {
            observer.prepare_node()?;
        }
        #[cfg(test)]
        record_prototype_row(body.len());
        let unique = !nodes.contains_key(&digest);
        same &= unique;
        if let Some((capture, _)) = prior {
            if let Some((old_tag, old_body)) = capture.original(&digest) {
                matched += usize::from(unique);
                same &= old_tag == tag && old_body == body.as_slice();
            }
        }
        nodes.insert(digest, (tag, body));
    }
    drop(rows);
    stmt.finalize().map_err(storage_error)?;
    same &= prior.is_some_and(|(_, count)| matched == count);
    let count = nodes.len();
    Ok((s_content::AuditCapture::from_hash_nodes(nodes), count, same))
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct PrototypeCaptureWork {
    pub capture_builds: u64,
    pub node_scans: u64,
    pub rebind_scans: u64,
    pub decoded_rows: u64,
    pub body_bytes: u64,
    pub digest_blob_borrows: u64,
    pub digest_vec_decode_calls: u64,
}
#[cfg(test)]
thread_local! {
    static PROTOTYPE_CAPTURE_WORK: std::cell::RefCell<PrototypeCaptureWork> = Default::default();
}
#[cfg(test)]
fn record_prototype_row(body_bytes: usize) {
    PROTOTYPE_CAPTURE_WORK.with(|work| {
        let mut work = work.borrow_mut();
        work.decoded_rows += 1;
        work.body_bytes += body_bytes as u64;
    });
}
#[cfg(all(test, feature = "s_incremental"))]
pub(crate) fn prototype_capture_work_on_thread() -> PrototypeCaptureWork {
    PROTOTYPE_CAPTURE_WORK.with(|work| *work.borrow())
}

/// #1394：封闭测试取消策略。只能数检查点，不能执行任意回调或持有事务。
#[cfg(any(test, feature = "s_allocation_json_testonly"))]
pub(crate) struct CaptureCancellation {
    checks: std::cell::Cell<usize>,
    cancel_at: Option<usize>,
    deadline: Option<std::time::Instant>,
}
#[cfg(any(test, feature = "s_allocation_json_testonly"))]
impl CaptureCancellation {
    #[cfg(test)]
    pub(crate) fn never() -> Self {
        Self {
            checks: std::cell::Cell::new(0),
            cancel_at: None,
            deadline: None,
        }
    }
    #[cfg(test)]
    fn at_check(check: usize) -> Self {
        Self {
            checks: std::cell::Cell::new(0),
            cancel_at: Some(check),
            deadline: None,
        }
    }
    #[cfg(feature = "s_allocation_json_testonly")]
    pub(crate) fn until(deadline: Option<std::time::Instant>) -> Self {
        Self {
            checks: std::cell::Cell::new(0),
            cancel_at: None,
            deadline,
        }
    }
    fn check(&self) -> Result<(), CodecError> {
        if self
            .deadline
            .is_some_and(|d| std::time::Instant::now() >= d)
        {
            return Err(CodecError::new("verify_deadline", "捕获读集期限已到"));
        }
        let checks = self.checks.get().saturating_add(1);
        self.checks.set(checks);
        if self.cancel_at.is_some_and(|at| checks >= at) {
            Err(CodecError::new(
                "prototype_capture_cancelled",
                "测试捕获已取消",
            ))
        } else {
            Ok(())
        }
    }
}

/// #1394：显式测试额度，局部 capture 两个固定 Layout 的写前门。绝非全 audit 准入。
#[cfg(any(test, feature = "s_allocation_json_testonly"))]
pub(crate) fn capture_slab_for_prototype(
    tx: &Transaction<'_>,
    budget: &s_content::capture_allocation::OwnedBudget,
    cancellation: &CaptureCancellation,
) -> Result<s_content::capture_allocation::CaptureSlab, CodecError> {
    use s_content::capture_allocation::CaptureSlab;
    ensure_format(tx)?;
    // Two passes in the same transaction. Read borrowed BLOBs, never row.get::<Vec<u8>>.
    // No LENGTH/SUM allocation estimate and no count-to-byte unit mixing.
    fn borrowed_row<'a>(
        r: &'a mut newchan_rust::sqlite_checked::CheckedRow<'_>,
    ) -> Result<(NodeDigest, u8, &'a [u8]), CodecError> {
        let digest: NodeDigest = r
            .blob(0)
            .map_err(storage_error)?
            .try_into()
            .map_err(|_| storage_error("捕获摘要长度"))?;
        let tag: i64 = r.integer(1).map_err(storage_error)?;
        let tag: u8 = tag.try_into().map_err(|_| storage_error("捕获标签域"))?;
        let body = r.blob(2).map_err(storage_error)?;
        Ok((digest, tag, body))
    }
    let mut stmt = newchan_rust::sqlite_checked::CheckedStatement::prepare(
        tx,
        c"SELECT digest,tag,body FROM s_content_nodes ORDER BY digest",
    )
    .map_err(storage_error)?;
    let mut count = 0usize;
    let mut bodies = 0usize;
    {
        while let Some(mut r) = stmt.next().map_err(storage_error)? {
            cancellation.check()?;
            let (_, _, body) = borrowed_row(&mut r)?;
            count = count
                .checked_add(1)
                .ok_or_else(|| storage_error("节点数溢出"))?;
            bodies = bodies
                .checked_add(body.len())
                .ok_or_else(|| storage_error("body 字节数溢出"))?;
            budget.preflight(CaptureSlab::requested_bytes(count, bodies)?)?;
        }
    }
    cancellation.check()?;
    let mut slab = CaptureSlab::new(count, bodies, budget)?;
    stmt.reset().map_err(storage_error)?;
    {
        while let Some(mut r) = stmt.next().map_err(storage_error)? {
            cancellation.check()?;
            let (d, t, body) = borrowed_row(&mut r)?;
            slab.push(d, t, body)?;
        }
    }
    cancellation.check()?;
    stmt.finalize().map_err(storage_error)?;
    slab.finish()
}

#[cfg(all(
    test,
    not(feature = "s_lock_subset_testonly"),
    not(feature = "s_native_delta_subset_testonly")
))]
#[cfg(not(feature = "s_native_delta_part_a_testonly"))]
mod capture_allocation_tests {
    use super::*;
    use s_content::capture_allocation::{CaptureSlab, OwnedBudget, INCOMPLETE, LIMIT};

    fn fixture() -> Connection {
        let mut c = Connection::open_in_memory().unwrap();
        c.execute_batch("CREATE TABLE s_protocol_meta(singleton INTEGER,protocol_revision TEXT); INSERT INTO s_protocol_meta VALUES(1,'s-session/3');").unwrap();
        let tx = c.transaction().unwrap();
        init_schema(&tx).unwrap();
        s_content::write_value(
            &mut TxStore::new(&tx).unwrap(),
            &s_content::Value::String("x".repeat(5000)),
        )
        .unwrap();
        tx.commit().unwrap();
        c
    }
    fn required(tx: &Transaction<'_>) -> usize {
        let (n, bytes): (i64, i64) = tx
            .query_row(
                "SELECT count(*),sum(length(body)) FROM s_content_nodes",
                [],
                |r| Ok((r.get(0)?, r.get(1)?)),
            )
            .unwrap();
        CaptureSlab::requested_bytes(n.try_into().unwrap(), bytes.try_into().unwrap()).unwrap()
    }

    #[test]
    #[ignore = "requires caller-owned private SQLite copy; never connect original"]
    fn owned_current_capture_boundaries() {
        let mut c = Connection::open_with_flags(
            std::env::var("AUDIT_PROTOTYPE_DB").unwrap(),
            rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY,
        )
        .unwrap();
        let tx = c.transaction().unwrap();
        let min = required(&tx);
        let mut reports = Vec::new(); // Test report outside measured capture owners.
        for cap in [min - 1, min, min + 1] {
            let budget = OwnedBudget::new(cap);
            let capture = capture_slab_for_prototype(&tx, &budget, &CaptureCancellation::never());
            if cap < min {
                assert_eq!(capture.err().unwrap().code(), LIMIT);
                assert_eq!(budget.snapshot().copied_rows, 0);
                assert_eq!(budget.snapshot().allocation_attempts, 0);
            } else {
                let capture = capture.unwrap();
                assert_eq!(capture.snapshot().live_requested_layout_bytes, min);
                drop(capture);
            }
            assert_eq!(budget.snapshot().live_requested_layout_bytes, 0);
            reports.push(serde_json::json!({"case":"capture-boundary","meter":budget.snapshot()}));
        }
        for cap in [2 * min - 1, 2 * min, 2 * min + 1] {
            let budget = OwnedBudget::new(cap);
            let first =
                capture_slab_for_prototype(&tx, &budget, &CaptureCancellation::never()).unwrap();
            let clone = first.try_clone();
            if cap < 2 * min {
                assert_eq!(clone.err().unwrap().code(), LIMIT);
                assert_eq!(budget.snapshot().allocated_layouts, 2);
            } else {
                assert_eq!(budget.snapshot().live_requested_layout_bytes, 2 * min);
                drop(clone.unwrap());
            }
            drop(first);
            assert_eq!(budget.snapshot().live_requested_layout_bytes, 0);
            reports
                .push(serde_json::json!({"case":"simultaneous-clone","meter":budget.snapshot()}));
        }
        let result = serde_json::json!({"scope":"capture index and body requested Layout only", "whole_audit_admitted":false,"minimum_capture_bytes":min,"record_layout_bytes":CaptureSlab::requested_bytes(1,0).unwrap(),"cases":reports});
        std::fs::write(
            std::env::var("AUDIT_PROTOTYPE_REPORT").unwrap(),
            serde_json::to_vec_pretty(&result).unwrap(),
        )
        .unwrap();
        eprintln!("CURRENT_BOUNDARIES {result}");
    }

    #[test]
    #[ignore = "intentional RED control: unchanged legacy loader allocates despite candidate zero budget"]
    fn legacy_loader_red_exceeds_zero_payload() {
        let mut c = fixture();
        let tx = c.transaction().unwrap();
        let capture = capture_for_prototype(&tx).unwrap();
        let actual = capture.retention()["body_vec_capacity_bytes"]
            .as_u64()
            .unwrap();
        eprintln!("LEGACY_RED body_vec_capacity_bytes={actual} candidate_limit_bytes=0");
        assert_eq!(actual, 0, "旧 loader 没有写前门；此控制应失败");
    }

    #[test]
    fn capture_payload_exact_boundary_and_units() {
        let mut c = fixture();
        let tx = c.transaction().unwrap();
        let min = required(&tx);
        for cap in [min - 1, min, min + 1] {
            let budget = OwnedBudget::new(cap);
            let capture = capture_slab_for_prototype(&tx, &budget, &CaptureCancellation::never());
            if cap < min {
                assert_eq!(capture.err().unwrap().code(), LIMIT);
                let m = budget.snapshot();
                assert_eq!(m.allocated_layouts, 0);
                assert_eq!(m.copied_rows, 0);
            } else {
                let capture = capture.unwrap();
                assert_eq!(budget.snapshot().live_requested_layout_bytes, min);
                assert_eq!(
                    capture
                        .require_complete_audit_coverage()
                        .unwrap_err()
                        .code(),
                    INCOMPLETE
                );
                assert_eq!(budget.snapshot().allocated_layouts, 2);
                drop(capture);
            }
            assert_eq!(budget.snapshot().live_requested_layout_bytes, 0);
            eprintln!(
                "BOUNDARY {}",
                serde_json::to_string(&budget.snapshot()).unwrap()
            );
        }
        // A slot is NOT a byte: charge the actual columns, alignment and final padding.
        let (index, _) = std::alloc::Layout::array::<NodeDigest>(1)
            .unwrap()
            .extend(std::alloc::Layout::array::<usize>(1).unwrap())
            .unwrap();
        let (index, _) = index
            .extend(std::alloc::Layout::array::<u8>(1).unwrap())
            .unwrap();
        assert_eq!(
            CaptureSlab::requested_bytes(1, 0).unwrap(),
            index.pad_to_align().size()
        );
        assert!(CaptureSlab::requested_bytes(1, 0).unwrap() > 1);
        assert!(CaptureSlab::requested_bytes(usize::MAX, 1).is_err());
        let count: usize = tx
            .query_row("SELECT count(*) FROM s_content_nodes", [], |r| {
                r.get::<_, i64>(0).map(|n| usize::try_from(n).unwrap())
            })
            .unwrap();
        assert!(capture_slab_for_prototype(
            &tx,
            &OwnedBudget::new(count),
            &CaptureCancellation::never()
        )
        .is_err());
    }

    #[test]
    fn simultaneous_clones_release_cancel_and_failed_growth() {
        let mut c = fixture();
        let tx = c.transaction().unwrap();
        let min = required(&tx);
        let budget = OwnedBudget::new(2 * min - 1);
        let first =
            capture_slab_for_prototype(&tx, &budget, &CaptureCancellation::never()).unwrap();
        let before = budget.snapshot();
        assert_eq!(first.try_clone().err().unwrap().code(), LIMIT);
        assert_eq!(
            budget.snapshot().allocated_layouts,
            before.allocated_layouts
        );
        assert_eq!(budget.snapshot().copied_rows, before.copied_rows);
        drop(first);
        assert_eq!(budget.snapshot().live_requested_layout_bytes, 0);

        let budget = OwnedBudget::new(2 * min);
        let first =
            capture_slab_for_prototype(&tx, &budget, &CaptureCancellation::never()).unwrap();
        let second = first.try_clone().unwrap();
        assert_eq!(budget.snapshot().live_requested_layout_bytes, 2 * min);
        drop(first);
        assert_eq!(budget.snapshot().live_requested_layout_bytes, min);
        drop(second);
        assert_eq!(budget.snapshot().live_requested_layout_bytes, 0);
        eprintln!(
            "CLONE {}",
            serde_json::to_string(&budget.snapshot()).unwrap()
        );

        let count: usize = tx
            .query_row("SELECT count(*) FROM s_content_nodes", [], |r| {
                r.get::<_, i64>(0).map(|n| usize::try_from(n).unwrap())
            })
            .unwrap();
        // Before either pass, before first copy, after one row, and after all rows.
        for (at, allocations, copied_rows) in [
            (1, 0, 0),
            (count + 1, 0, 0),
            (count + 2, 2, 0),
            (count + 3, 2, 1),
            (2 * count + 2, 2, count as u64),
        ] {
            let budget = OwnedBudget::new(min);
            let cancellation = CaptureCancellation::at_check(at);
            let result = capture_slab_for_prototype(&tx, &budget, &cancellation);
            assert_eq!(result.err().unwrap().code(), "prototype_capture_cancelled");
            let m = budget.snapshot();
            assert_eq!(cancellation.checks.get(), at);
            assert_eq!(m.copied_rows, copied_rows);
            assert_eq!(m.allocated_layouts, allocations);
            assert_eq!(m.live_requested_layout_bytes, 0);
            assert_eq!(m.allocated_layouts, m.released_layouts);
            eprintln!(
                "CLOSED_CANCEL at={at} {}",
                serde_json::to_string(&m).unwrap()
            );
        }

        let budget = OwnedBudget::new(1024);
        let mut slab = CaptureSlab::new(1, 1, &budget).unwrap();
        assert_eq!(slab.push([0; 32], 0, &[0; 2]).unwrap_err().code(), LIMIT);
        assert_eq!(budget.snapshot().copied_rows, 0);
        assert!(slab.finish().is_err());
        assert_eq!(budget.snapshot().live_requested_layout_bytes, 0);
    }

    #[test]
    fn borrowed_oversized_body_and_error_cleanup() {
        let mut c = fixture();
        let tx = c.transaction().unwrap();
        // SQLite owns this corrupt row. The capture loader must not first obtain an owned Vec.
        tx.execute("UPDATE s_content_nodes SET body=zeroblob(1048576) WHERE digest=(SELECT min(digest) FROM s_content_nodes)", []).unwrap();
        let budget = OwnedBudget::new(4096);
        assert_eq!(
            capture_slab_for_prototype(&tx, &budget, &CaptureCancellation::never())
                .err()
                .unwrap()
                .code(),
            LIMIT
        );
        assert_eq!(budget.snapshot().allocated_layouts, 0);
        assert_eq!(budget.snapshot().copied_body_bytes, 0);
        tx.execute("UPDATE s_content_nodes SET body='not-blob' WHERE digest=(SELECT min(digest) FROM s_content_nodes)", []).unwrap();
        assert_eq!(
            capture_slab_for_prototype(&tx, &budget, &CaptureCancellation::never())
                .err()
                .unwrap()
                .code(),
            code::SOURCE
        );
        assert_eq!(budget.snapshot().live_requested_layout_bytes, 0);
        eprintln!(
            "BORROWED_REJECT {}",
            serde_json::to_string(&budget.snapshot()).unwrap()
        );
    }

    #[test]
    fn slab_owner_preserves_bytes_digest_errors_and_cold_binding() {
        let mut c = fixture();
        let tx = c.transaction().unwrap();
        let capture_required = required(&tx);
        // This semantic fixture also verifies through same-ledger memo/work owners.
        // Exact capture-only admission remains locked by the separate boundary tests.
        let verification_testonly_headroom = 1024 * 1024;
        let budget = OwnedBudget::new(
            capture_required
                .checked_add(verification_testonly_headroom)
                .unwrap(),
        );
        let slab = capture_slab_for_prototype(&tx, &budget, &CaptureCancellation::never()).unwrap();
        assert_eq!(
            budget.snapshot().live_requested_layout_bytes,
            capture_required
        );
        let legacy = capture_for_prototype(&tx).unwrap();
        let mut stmt = tx.prepare("SELECT digest FROM s_content_nodes").unwrap();
        let mut rows = stmt.query([]).unwrap();
        while let Some(row) = rows.next().unwrap() {
            let digest: NodeDigest = row
                .get_ref(0)
                .unwrap()
                .as_blob()
                .unwrap()
                .try_into()
                .unwrap();
            assert_eq!(slab.original(&digest), legacy.original(&digest));
        }
        drop(rows);
        drop(stmt);
        let root = s_content::write_value(
            &mut s_content::MemoryNodes::new(),
            &s_content::Value::String("x".repeat(5000)),
        )
        .unwrap()
        .content_ref();
        let capture = s_content::AuditCapture::from_slab_for_allocation_prototype(slab);
        capture.verify(&root, s_content::Mode::Public).unwrap();
        let mut bad = root.clone();
        bad.extent = Some(4999);
        assert_eq!(
            capture
                .verify(&bad, s_content::Mode::Public)
                .unwrap_err()
                .code(),
            code::EXTENT
        );
        drop(capture);
        assert_eq!(budget.snapshot().live_requested_layout_bytes, 0);
        tx.execute(
            "UPDATE s_content_nodes SET body=zeroblob(length(body)) WHERE tag=16",
            [],
        )
        .unwrap();
        let broken = s_content::AuditCapture::from_slab_for_allocation_prototype(
            capture_slab_for_prototype(&tx, &budget, &CaptureCancellation::never()).unwrap(),
        );
        assert_eq!(
            budget.snapshot().live_requested_layout_bytes,
            capture_required
        );
        for _ in 0..2 {
            assert_eq!(
                broken
                    .verify(&root, s_content::Mode::Public)
                    .unwrap_err()
                    .code(),
                code::NODE_DIGEST
            );
        }
        drop(broken);
        assert_eq!(budget.snapshot().live_requested_layout_bytes, 0);
    }
}

// #1394 编译负例：闭包在两遍间写同事务的旧调用必须被类型边界拒绝。
// cargo rustc --release --features s_session --bin s_structure_session -- --test --cfg issue1394_capture_callback_refusal
#[cfg(all(test, issue1394_capture_callback_refusal))]
fn capture_callback_must_not_compile(
    tx: &Transaction<'_>,
    budget: &s_content::capture_allocation::OwnedBudget,
    n: usize,
) {
    let mut calls = 0;
    let _ = capture_slab_for_prototype(tx, budget, || {
        calls += 1;
        if calls == n + 1 {
            tx.execute("UPDATE s_content_nodes SET body=zeroblob(length(body))", [])
                .unwrap();
        }
        false
    });
}
