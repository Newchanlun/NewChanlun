//! #1372：一次新鲜独立索引捕获，按代核出生/撤回与封存原件；旧前缀须精确重核依赖才复用。
//! 每批原件仍完整读取。累计 batch 自身的历史字节不会凭此变成 O(page)。
use super::*;
use std::collections::BTreeSet;
#[path = "audit/mixed.rs"]
pub(crate) mod mixed;
const WITNESSES_SQL: &str =
    "SELECT witness_id,published_generation,object_id,slot,merged_source_index,
                        merged_high,merged_low,merged_open,merged_close,raw_json FROM witnesses";
const OBSERVATIONS_SQL: &str =
    "SELECT observation_id,published_generation,batch_id,kind,window_start,window_mid,
                        window_end,reason,detail_json FROM observations";
const RELATIONS_SQL: &str =
    "SELECT subject,relation_type,object,published_generation FROM relations";

fn number(v: &Value, key: &str) -> Result<i64, String> {
    parse_canonical_i64(
        v[key].as_str().ok_or("StorageUnavailable：索引整数缺失")?,
        key,
    )
    .map_err(|e| format!("StorageUnavailable：{e}"))
}
fn identity(v: &Value, field: &str) -> Result<String, String> {
    if field == "relations" {
        return Ok(canonical_json(v));
    }
    let key = match field {
        "witnesses" => "witness_id",
        "observations" => "observation_id",
        _ => "object_id",
    };
    Ok(v[key]
        .as_str()
        .ok_or("StorageUnavailable：索引身份缺失")?
        .to_string())
}

/// 严格相等快速集合对拍：当两侧都是等长对象数组、指定顶层字符串键（不受 `legacy_payload_projection` 改动）
/// 在两侧均唯一且逐项满足 `strict_json_eq` 时，其规范化排序串向量必然一一相等且无重复。
/// 任一前提不成立立即返回 `false` 退回 `same_records_against_iter`，保持错误优先次序与文案逐字一致。
fn same_unique_keyed_objects_fast<'a>(
    actual: &Value,
    expected: impl IntoIterator<Item = &'a Value>,
    id_key: &str,
) -> bool {
    let Some(actual_arr) = actual.as_array() else {
        return false;
    };
    let expected_iter = expected.into_iter();
    if actual_arr.is_empty() {
        return expected_iter.count() == 0;
    }
    let mut expected_map = std::collections::HashMap::with_capacity(actual_arr.len());
    for item in expected_iter {
        if !item.is_object() {
            return false;
        }
        let Some(key) = item.get(id_key).and_then(Value::as_str) else {
            return false;
        };
        if expected_map.insert(key, item).is_some() {
            return false;
        }
    }
    if expected_map.len() != actual_arr.len() {
        return false;
    }
    for item in actual_arr {
        if !item.is_object() {
            return false;
        }
        let Some(key) = item.get(id_key).and_then(Value::as_str) else {
            return false;
        };
        let Some(exp) = expected_map.remove(key) else {
            return false;
        };
        if !strict_json_eq(item, exp) {
            return false;
        }
    }
    expected_map.is_empty()
}

/// 严格 JSON 值相等（区分 `-0.0` 与 `0.0` 及整型与浮点），确保短路比较与 `canonical_json` 口径一致。
#[inline]
fn wire_int_eq_value(raw: &Value, expected: &Value) -> bool {
    let Ok(n) = exact_wire_integer(raw) else {
        return false;
    };
    expected
        .as_str()
        .and_then(|s| parse_canonical_i64(s, "").ok())
        == Some(n)
}

fn batch_record_matches_stored_active(
    record: &Value,
    stored: &Value,
    raw_json: &[String; 3],
    old: Option<&Value>,
    delta_batch_id: &Value,
) -> bool {
    if !record.is_object() || !stored.is_object() {
        return false;
    }
    if tb02a::typed(record) != tb02a::typed(stored) {
        return false;
    }
    if !record
        .get("withdrawn_generation")
        .is_none_or(Value::is_null)
        || !record.get("withdrawal_reason").is_none_or(Value::is_null)
        || !record.get("superseded_by").is_none_or(Value::is_null)
    {
        return false;
    }
    if !wire_int_eq_value(&record["object_revision"], &stored["object_revision"]) {
        return false;
    }
    let expected_batch = old.map_or(delta_batch_id, |o| &o["batch_id"]);
    if !strict_json_eq(expected_batch, &stored["batch_id"]) {
        return false;
    }
    // 仍校验 record 自身首次/发布代号是合法整数，避免 old 覆盖掩盖非法数字报错。
    if let Some(old) = old {
        if exact_wire_integer(&record["first_known_generation"]).is_err()
            || exact_wire_integer(&record["published_generation"]).is_err()
            || !strict_json_eq(
                &old["first_known_generation"],
                &stored["first_known_generation"],
            )
            || !strict_json_eq(&old["first_known_cut"], &stored["first_known_cut"])
            || !strict_json_eq(
                &old["published_generation"],
                &stored["published_generation"],
            )
        {
            return false;
        }
    } else if !wire_int_eq_value(
        &record["first_known_generation"],
        &stored["first_known_generation"],
    ) || !strict_json_eq(&record["first_known_cut"], &stored["first_known_cut"])
        || !wire_int_eq_value(
            &record["published_generation"],
            &stored["published_generation"],
        )
    {
        return false;
    }
    if tb02a::typed(record) {
        if tb02a::checked_fact_kind(record).is_err() {
            return false;
        }
        strict_json_eq(&record["kind"], &stored["kind"])
            && strict_json_eq(&record["fact_key"], &stored["fact_key"])
            && record["payload_json"].as_str() == Some(raw_json[0].as_str())
            && record["input_refs_json"].as_str() == Some(raw_json[1].as_str())
            && record["source_coords_json"].as_str() == Some(raw_json[2].as_str())
    } else {
        strict_json_eq(&record["kind"], &stored["kind"])
            && strict_json_eq(&record["branch"], &stored["branch"])
            && strict_json_eq(&record["dir_ab"], &stored["dir_ab"])
            && strict_json_eq(&record["dir_bc"], &stored["dir_bc"])
            && wire_int_eq_value(&record["window_start"], &stored["window_start"])
            && wire_int_eq_value(&record["window_mid"], &stored["window_mid"])
            && wire_int_eq_value(&record["window_end"], &stored["window_end"])
            && record["comparisons_json"].as_str() == Some(raw_json[0].as_str())
            && record["input_refs_json"].as_str() == Some(raw_json[1].as_str())
            && record["source_coords_json"].as_str() == Some(raw_json[2].as_str())
    }
}

/// 零克隆核对单条 `raw_bars` 成员投影后是否与 `stored` 严格相等；任一前提不满足退回 `project_witness_wire`。
fn raw_bar_matches_wire(bar: &Value, stored: &Value) -> bool {
    let (Some(bar_map), Some(stored_map)) = (bar.as_object(), stored.as_object()) else {
        return false;
    };
    let is_tb02a =
        bar_map.get("schema_revision").and_then(Value::as_str) == Some(tb02a::RAW_SCHEMA);
    if is_tb02a
        && !["schema_revision", "open", "high", "low", "close"]
            .iter()
            .all(|k| bar_map.contains_key(*k))
    {
        return false;
    }
    let expected_len = bar_map.len() - usize::from(is_tb02a && bar_map.contains_key("price"));
    if stored_map.len() != expected_len {
        return false;
    }
    if !bar_map.contains_key("seq") {
        return false;
    }
    for (k, v) in bar_map {
        if is_tb02a && k == "price" {
            continue;
        }
        let Some(sv) = stored_map.get(k) else {
            return false;
        };
        let matched = match k.as_str() {
            "seq" | "revision" => wire_int_eq_value(v, sv),
            "supersedes_revision" => {
                if v.is_null() {
                    sv.is_null()
                } else {
                    v.is_i64() && wire_int_eq_value(v, sv)
                }
            }
            _ => strict_json_eq(v, sv),
        };
        if !matched {
            return false;
        }
    }
    true
}

/// 零克隆核对封存批次原始 witness 投影后是否与独立索引 `stored` 严格相等；任一失配退回 `project_witness_wire`。
fn witness_matches_stored(w: &Value, stored: &Value) -> bool {
    let (Some(w_map), Some(s_map)) = (w.as_object(), stored.as_object()) else {
        return false;
    };
    if s_map.len() != 9 {
        return false;
    }
    fn map_field<'a>(m: &'a serde_json::Map<String, Value>, k: &str) -> &'a Value {
        m.get(k).unwrap_or(&Value::Null)
    }
    let (
        Some(s_wit_id),
        Some(s_obj_id),
        Some(s_slot),
        Some(s_merged_idx),
        Some(s_high),
        Some(s_low),
        Some(s_open),
        Some(s_close),
        Some(s_bars_val),
    ) = (
        s_map.get("witness_id"),
        s_map.get("object_id"),
        s_map.get("slot"),
        s_map.get("merged_source_index"),
        s_map.get("merged_high"),
        s_map.get("merged_low"),
        s_map.get("merged_open"),
        s_map.get("merged_close"),
        s_map.get("raw_bars"),
    )
    else {
        return false;
    };
    if !strict_json_eq(map_field(w_map, "witness_id"), s_wit_id)
        || !strict_json_eq(map_field(w_map, "object_id"), s_obj_id)
        || !wire_int_eq_value(map_field(w_map, "slot"), s_slot)
        || !wire_int_eq_value(map_field(w_map, "merged_source_index"), s_merged_idx)
        || !strict_json_eq(map_field(w_map, "merged_high"), s_high)
        || !strict_json_eq(map_field(w_map, "merged_low"), s_low)
        || !strict_json_eq(map_field(w_map, "merged_open"), s_open)
        || !strict_json_eq(map_field(w_map, "merged_close"), s_close)
    {
        return false;
    }
    let (Some(w_bars), Some(s_bars)) = (
        map_field(w_map, "raw_bars").as_array(),
        s_bars_val.as_array(),
    ) else {
        return false;
    };
    w_bars.len() == s_bars.len()
        && w_bars
            .iter()
            .zip(s_bars.iter())
            .all(|(wb, sb)| raw_bar_matches_wire(wb, sb))
}

fn project_batch_objects(
    batch_objects: &[Value],
    active: &BTreeMap<String, std::sync::Arc<Value>>,
    delta_batch_id: &Value,
) -> Result<Vec<Value>, String> {
    let mut batch_next = Vec::with_capacity(batch_objects.len());
    for record in batch_objects {
        let mut wire = project_object_wire(record)?;
        wire["batch_id"] = delta_batch_id.clone();
        let wire_id = wire["object_id"]
            .as_str()
            .ok_or("StorageUnavailable：索引身份缺失")?;
        if let Some(old) = active.get(wire_id) {
            for key in [
                "batch_id",
                "first_known_generation",
                "first_known_cut",
                "published_generation",
            ] {
                wire[key] = old[key].clone();
            }
        }
        batch_next.push(wire);
    }
    Ok(batch_next)
}

pub(super) fn strict_json_eq(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Null, Value::Null) => true,
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Number(x), Value::Number(y)) => {
            if x.is_f64() || y.is_f64() {
                x.is_f64()
                    && y.is_f64()
                    && x.as_f64().map(f64::to_bits) == y.as_f64().map(f64::to_bits)
            } else {
                x == y
            }
        }
        (Value::String(x), Value::String(y)) => x == y,
        (Value::Array(x), Value::Array(y)) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(u, v)| strict_json_eq(u, v))
        }
        (Value::Object(x), Value::Object(y)) => {
            x.len() == y.len()
                && x.iter()
                    .all(|(k, v1)| y.get(k).is_some_and(|v2| strict_json_eq(v1, v2)))
        }
        _ => false,
    }
}

/// 共享不可变投影的**唯一保留量**记账：同一份原件（同一个 `Arc`）只算一次规范源字节，
/// 不按持有视图的个数重复计费。
fn account_unique(seen: &mut BTreeSet<usize>, total: &mut usize, value: &std::sync::Arc<Value>) {
    if seen.insert(std::sync::Arc::as_ptr(value) as usize) {
        *total = total.saturating_add(canonical_json(value).len());
    }
}

struct Family {
    name: &'static str,
    /// 独立索引行的**不可变原件投影**：一份记录只保留一份，按唯一保留量记账。
    /// 规范串按需惰性物化（仅在 `strict_json_eq` 失配或 `source_bytes` 记账时触发），记账字节数不变。
    records: BTreeMap<String, (std::sync::Arc<Value>, std::sync::OnceLock<String>, i64)>,
    born: BTreeMap<i64, BTreeSet<String>>,
    seen: BTreeSet<String>,
}
impl Family {
    /// 从**独立索引行**直接读该族的完整记录与出生代。
    ///
    /// 不复用公开快照作为必经中间件：快照会把全库（含原始历史与目录）一并物化，而审计只需要
    /// 这三族索引行本身。记录形状与同 cut 快照逐字段一致（同一组列、同一投影规则）。
    fn capture(conn: &Connection, name: &'static str) -> Result<Self, String> {
        let (sql, project): (
            &str,
            fn(&rusqlite::Row<'_>) -> rusqlite::Result<(String, Option<i64>, Value)>,
        ) = match name {
            "witnesses" => (WITNESSES_SQL, |r| {
                let id: String = r.get(0)?;
                let born_gen = r.get::<_, i64>(1)?;
                let record = json!({
                    "witness_id": id.clone(),
                    "object_id": r.get::<_, String>(2)?,
                    "slot": r.get::<_, i64>(3)?.to_string(),
                    "merged_source_index": r.get::<_, i64>(4)?.to_string(),
                    "merged_high": r.get::<_, String>(5)?,
                    "merged_low": r.get::<_, String>(6)?,
                    "merged_open": r.get::<_, String>(7)?,
                    "merged_close": r.get::<_, String>(8)?,
                    "raw_bars": project_raw_bars(&json_column(r, 9, JsonShape::Array)?)
                        .map_err(|e| json_column_error(9, e))?,
                });
                Ok((id, Some(born_gen), record))
            }),
            "observations" => (OBSERVATIONS_SQL, |r| {
                let id: String = r.get(0)?;
                let born_gen = r.get::<_, i64>(1)?;
                let record = json!({
                    "observation_id": id.clone(),
                    "batch_id": r.get::<_, String>(2)?,
                    "kind": r.get::<_, String>(3)?,
                    "window_start": r.get::<_, Option<i64>>(4)?,
                    "window_mid": r.get::<_, Option<i64>>(5)?,
                    "window_end": r.get::<_, Option<i64>>(6)?,
                    "reason": r.get::<_, String>(7)?,
                    "detail": json_column(r, 8, JsonShape::Object)?,
                });
                Ok((id, Some(born_gen), record))
            }),
            "relations" => (RELATIONS_SQL, |r| {
                let subject: String = r.get(0)?;
                let relation_type: String = r.get(1)?;
                let object: String = r.get(2)?;
                let born_gen = r.get::<_, i64>(3)?;
                let record = json!({
                    "subject": subject,
                    "relation_type": relation_type,
                    "object": object,
                });
                let id = canonical_json(&record);
                Ok((id, Some(born_gen), record))
            }),
            _ => return Err("StorageUnavailable：未知索引族".into()),
        };
        let mut result = Self {
            name,
            records: BTreeMap::new(),
            born: BTreeMap::new(),
            seen: BTreeSet::new(),
        };
        let mut q = conn.prepare_cached(sql).map_err(|e| e.to_string())?;
        let mut rows = q.query([]).map_err(|e| e.to_string())?;
        let is_relations = name == "relations";
        while let Some(r) = rows.next().map_err(|e| e.to_string())? {
            let (id, generation, record) = project(r).map_err(|e| e.to_string())?;
            let g = generation.ok_or("StorageUnavailable：索引缺出生代")?;
            if !is_relations && identity(&record, name)? != id {
                return Err(format!(
                    "StorageUnavailable：{name} 独立索引身份与其记录不一致"
                ));
            }
            match result.records.entry(id) {
                std::collections::btree_map::Entry::Occupied(_) => {
                    return Err(format!("StorageUnavailable：{name} 重复身份"));
                }
                std::collections::btree_map::Entry::Vacant(slot) => {
                    result.born.entry(g).or_default().insert(slot.key().clone());
                    // relations 只含三个 String 键，legacy_payload_projection 恒等，id 已是 canonical_json(&record)。
                    // witnesses/observations 惰性按需计算规范串：常规命中 strict_json_eq，无需在 capture 阶段提前序列化。
                    let canonical = std::sync::OnceLock::new();
                    if is_relations {
                        let _ = canonical.set(slot.key().clone());
                    }
                    slot.insert((std::sync::Arc::new(record), canonical, g));
                }
            }
        }
        Ok(result)
    }
    /// 本代 Delta 与该族独立索引对拍。
    ///
    /// - 内容必须逐字一致，且首次发布代不得晚于本代；
    /// - 未在本审计中出现过的成员，其持久发布代必须恰为本代；
    /// - 封存批次自称的成员必须有独立索引端点（不得只凭批次自称存在）；
    /// - `changes-only` 域另核「本代 Delta 精确等于本代首次发布集」：漏 birth 与伪旧 member 都拒绝。
    fn verify_delta_part(&mut self, delta: &Value, g: i64) -> Result<BTreeSet<String>, String> {
        let mut present = BTreeSet::new();
        for record in required_array(delta, self.name)? {
            let id = identity(record, self.name)?;
            if !present.insert(id.clone()) {
                return Err(format!("StorageUnavailable：{} Delta 重复身份", self.name));
            }
            let (stored, canonical, born) = self
                .records
                .get(&id)
                .ok_or("StorageUnavailable：Delta 没有独立索引端点")?;
            let already_seen = self.seen.contains(&id);
            if *born > g
                || (!already_seen && *born != g)
                || (!strict_json_eq(stored.as_ref(), record)
                    && canonical
                        .get_or_init(|| canonical_json_legacy_projected(stored))
                        .as_str()
                        != canonical_json_legacy_projected(record))
            {
                return Err(format!(
                    "StorageUnavailable：{} 内容/首次发布代不一致",
                    self.name
                ));
            }
            if !already_seen {
                self.seen.insert(id);
            }
        }
        Ok(present)
    }
    fn verify_batch_witnesses_fast(&self, batch_witnesses: &[Value], g: i64) -> bool {
        let mut batch_ids = std::collections::HashSet::with_capacity(batch_witnesses.len());
        for w in batch_witnesses {
            let Some(id) = w.get("witness_id").and_then(Value::as_str) else {
                return false;
            };
            if !batch_ids.insert(id) {
                return false;
            }
            let Some((stored, _, born)) = self.records.get(id) else {
                return false;
            };
            if *born > g || !witness_matches_stored(w, stored.as_ref()) {
                return false;
            }
        }
        self.born
            .get(&g)
            .is_none_or(|born_g| born_g.iter().all(|id| batch_ids.contains(id.as_str())))
    }
    fn verify_delta_only_changes_only(&mut self, delta: &Value, g: i64) -> Result<(), String> {
        let present = self.verify_delta_part(delta, g)?;
        let empty_born = BTreeSet::new();
        let born_g = self.born.get(&g).unwrap_or(&empty_born);
        if &present != born_g {
            return Err(format!(
                "StorageUnavailable：{} 本代 Delta 不等于本代首次发布集（漏 birth 或伪旧 member）",
                self.name
            ));
        }
        Ok(())
    }
    fn verify<'a>(
        &mut self,
        delta: &Value,
        g: i64,
        mode: delta_storage::Mode,
        batch_records: impl IntoIterator<Item = &'a Value>,
    ) -> Result<(), String> {
        let present = self.verify_delta_part(delta, g)?;
        let mut batch_ids = BTreeSet::new();
        for record in batch_records {
            let id = identity(record, self.name)?;
            let (stored, canonical, born) = {
                if !batch_ids.insert(id.clone()) {
                    return Err(format!(
                        "StorageUnavailable：{} 封存批次重复身份",
                        self.name
                    ));
                }
                self.records.get(&id).ok_or_else(|| {
                    format!(
                        "StorageUnavailable：{} 封存批次成员没有独立索引端点",
                        self.name
                    )
                })?
            };
            if *born > g
                || (!std::ptr::eq(record, stored.as_ref())
                    && !strict_json_eq(stored.as_ref(), record)
                    && canonical
                        .get_or_init(|| canonical_json_legacy_projected(stored))
                        .as_str()
                        != canonical_json_legacy_projected(record))
            {
                return Err(format!(
                    "StorageUnavailable：{} 封存批次内容/发布代与独立索引不一致",
                    self.name
                ));
            }
        }
        let empty_born = BTreeSet::new();
        let born_g = self.born.get(&g).unwrap_or(&empty_born);
        if mode.changes_only() {
            if &present != born_g {
                return Err(format!(
                    "StorageUnavailable：{} 本代 Delta 不等于本代首次发布集（漏 birth 或伪旧 member）",
                    self.name
                ));
            }
            if !born_g.is_subset(&batch_ids) {
                return Err(format!(
                    "StorageUnavailable：{} 封存批次缺本代首次成员",
                    self.name
                ));
            }
        } else if !born_g.is_subset(&present) {
            return Err(format!(
                "StorageUnavailable：{} 本代索引出生未出现在 Delta",
                self.name
            ));
        }
        Ok(())
    }
    fn finish(&self) -> Result<(), String> {
        if self.seen.len() != self.records.len() {
            return Err(format!(
                "StorageUnavailable：{} 存在不可达幽灵行",
                self.name
            ));
        }
        Ok(())
    }
}

pub(super) struct AuditWalk {
    /// 活动集 / 出生 / 撤回三视图共享同一份不可变对象投影（`Arc`），
    /// 一个对象在内存里只留一份；#1394 之前每个视图各持一份深拷贝。
    active: BTreeMap<String, std::sync::Arc<Value>>,
    births: BTreeMap<i64, Vec<std::sync::Arc<Value>>>,
    deaths: BTreeMap<i64, Vec<std::sync::Arc<Value>>>,
    witnesses: Family,
    relations: Family,
    observations: Family,
    original_observations: BTreeMap<String, std::sync::Arc<Value>>,
    raw: Vec<Value>,
    objects: BTreeMap<String, std::sync::Arc<Value>>,
    /// 同次捕获中独立索引表原始 JSON 文本列（shape: comparisons/input_refs/source_coords；
    /// typed: payload/input_refs/source_coords），仅用于 changes_only 下无解析快对拍；
    /// `finish` 时清空释放，不进入持久保留缓存。
    raw_object_json: std::collections::HashMap<String, [String; 3]>,
}
impl AuditWalk {
    /// 一次新鲜捕获：对象与三族独立索引直接读各自的行，原始历史由调用方在同一次读集中读入。
    ///
    /// **不经 `read_snapshot_in_tx`**：公开快照会把全库（含 raw_history、catalog、发布头）整体
    /// 物化，而审计只需要对象/见证/关系/观察四族。这里也没有第二次复制：记录直接取自索引行。
    #[cfg(test)]
    pub(super) fn capture(conn: &Connection, raw: &[Value]) -> Result<Self, String> {
        Self::capture_with(conn, raw, None)
    }
    pub(super) fn capture_with(
        conn: &Connection,
        raw: &[Value],
        preverified_facts: Option<
            &std::collections::HashMap<String, crate::v3::native_shared::NativeArc<[u8]>>,
        >,
    ) -> Result<Self, String> {
        let mut raw_object_json = std::collections::HashMap::new();
        let (objects, withdrawn) =
            read_objects_view_with_raw(conn, None, preverified_facts, Some(&mut raw_object_json))?;
        let mut result = Self {
            active: BTreeMap::new(),
            births: BTreeMap::new(),
            deaths: BTreeMap::new(),
            witnesses: Family::capture(conn, "witnesses")?,
            relations: Family::capture(conn, "relations")?,
            observations: Family::capture(conn, "observations")?,
            original_observations: BTreeMap::new(),
            raw: raw.to_vec(),
            objects: BTreeMap::new(),
            raw_object_json,
        };
        for o in objects.into_iter().chain(withdrawn.into_iter()) {
            let id = identity(&o, "objects")?;
            match result.objects.entry(id) {
                std::collections::btree_map::Entry::Occupied(_) => {
                    return Err("StorageUnavailable：对象重复身份".into());
                }
                std::collections::btree_map::Entry::Vacant(slot) => {
                    let first_gen = number(&o, "first_known_generation")?;
                    let withdrawn_gen = if !o["withdrawn_generation"].is_null() {
                        Some(number(&o, "withdrawn_generation")?)
                    } else {
                        None
                    };
                    // 三个视图共享同一份不可变投影，直接移动所有权零深拷贝。
                    let shared = std::sync::Arc::new(o);
                    slot.insert(shared.clone());
                    result
                        .births
                        .entry(first_gen)
                        .or_default()
                        .push(shared.clone());
                    if let Some(wg) = withdrawn_gen {
                        result.deaths.entry(wg).or_default().push(shared);
                    }
                }
            }
        }
        Ok(result)
    }
    /// 以当前独立索引重建旧前缀的全部输入；只允许新增代的出生/撤回。
    /// 旧 raw（包括前次 pending）、三类独立内容与出生代、全部对象原字段都须相同。
    pub(super) fn resume_from(&mut self, old: &Self, generation: i64) -> bool {
        if self.raw.len() < old.raw.len() || self.raw[..old.raw.len()] != old.raw {
            return false;
        }
        for (current, previous) in [
            (&self.witnesses, &old.witnesses),
            (&self.relations, &old.relations),
            (&self.observations, &old.observations),
        ] {
            if previous.records.iter().any(|(id, (pv, _, pg))| {
                !current
                    .records
                    .get(id)
                    .is_some_and(|(cv, _, cg)| strict_json_eq(cv, pv) && cg == pg)
            }) || current
                .records
                .iter()
                .any(|(id, (_, _, g))| *g <= generation && !previous.records.contains_key(id))
            {
                return false;
            }
        }
        let mut matched = 0;
        for (id, record) in &self.objects {
            let Ok(born) = number(record, "first_known_generation") else {
                return false;
            };
            if born > generation {
                continue;
            }
            // 未发生撤回的对象不做任何深拷贝：直接借共享投影比对。
            let at_previous: std::borrow::Cow<'_, Value> =
                if record["withdrawn_generation"].is_null() {
                    std::borrow::Cow::Borrowed(record.as_ref())
                } else {
                    let Ok(withdrawn) = number(record, "withdrawn_generation") else {
                        return false;
                    };
                    if withdrawn <= generation {
                        std::borrow::Cow::Borrowed(record.as_ref())
                    } else {
                        let mut projected = record.as_ref().clone();
                        for key in ["withdrawn_generation", "withdrawal_reason", "superseded_by"] {
                            projected[key] = Value::Null;
                        }
                        projected["lifecycle"] = json!("active");
                        std::borrow::Cow::Owned(projected)
                    }
                };
            let same = old
                .objects
                .get(id)
                .is_some_and(|prev| prev.as_ref() == at_previous.as_ref());
            if !same {
                return false;
            }
            matched += 1;
        }
        if matched != old.objects.len() {
            return false;
        }
        // 上述证明全部成功之后才移动游标；失败时 self 仍是可从代1完整核验的新鲜捕获。
        self.births.retain(|g, _| *g > generation);
        self.deaths.retain(|g, _| *g > generation);
        self.active = old.active.clone();
        self.witnesses.seen = old.witnesses.seen.clone();
        self.relations.seen = old.relations.seen.clone();
        self.observations.seen = old.observations.seen.clone();
        self.original_observations = old.original_observations.clone();
        // 续跑后 self.active 来自旧缓存对象投影而非本次 self.objects，清空 raw_object_json
        // 强制后续 verify 走严格比对 index_next 的标准慢路径，防止符号零等差异被绕过。
        self.raw_object_json.clear();
        true
    }
    pub(super) fn source_bytes(&self) -> usize {
        // 对每个持久缓存投影按规范源字节记账；**共享原件按唯一保留量记账**——同一份不可变投影
        // 被多个视图（objects / births / deaths / active / original_observations）引用时只算一次，
        // 不按持有处重复计费。这是记账口径，不是 RSS 估算。
        let mut n = 0usize;
        let mut seen: BTreeSet<usize> = BTreeSet::new();
        for v in self
            .active
            .values()
            .chain(self.objects.values())
            .chain(self.original_observations.values())
            .chain(self.births.values().flatten())
            .chain(self.deaths.values().flatten())
        {
            account_unique(&mut seen, &mut n, v);
        }
        // 原始历史是逐条独立投影（不与其它视图共享），按条记账。
        for v in &self.raw {
            n = n.saturating_add(canonical_json(v).len());
        }
        for f in [&self.witnesses, &self.relations, &self.observations] {
            for (id, (v, c, _)) in &f.records {
                account_unique(&mut seen, &mut n, v);
                let c_len = c.get_or_init(|| canonical_json_legacy_projected(v)).len();
                n = n.saturating_add(id.len() + c_len + 8);
            }
            for id in &f.seen {
                n = n.saturating_add(id.len());
            }
            for id in f.born.values().flatten() {
                n = n.saturating_add(id.len() + 8);
            }
        }
        n
    }
    /// **三方强相等**：全量 batch 正规化（①）/ 新鲜独立索引（②）/ base active + Delta（③）
    /// 必须给出逐字段相同的完整 next active。旧实现假定「Delta upserts == 完整活动集」，
    /// changes-only 域下该假定不成立，但完整结果核验不得取消。
    ///
    /// 三个活动集都用同一 wire 投影比较，故撤回字段（`withdrawn_generation`/`withdrawal_reason`/
    /// `superseded_by`/`lifecycle`）与四个首次元数据（first_known_generation/first_known_cut/
    /// batch_id/published_generation）都在比较面内；本代死亡对象另按撤回历史单独核。
    pub(super) fn verify(
        &mut self,
        delta: &Value,
        g: i64,
        batch: &Value,
        mode: delta_storage::Mode,
    ) -> Result<(), String> {
        verify_delta_evidence(delta, batch)?;

        // ① 正规化 full batch：同 ID 沿用既有首次元数据（batch 自身封存的是本代元数据投影）。
        // changes_only 快路径：若每条 record 的原始 JSON 列与标量字段均与独立索引原件逐字节一致且 ID 唯一，
        // 则免除全量 project_object_wire 的反复 JSON 重解析与 Value 克隆；任一失配立即在 ②/③ 之前回退原慢路径，
        // 保持错误文案与优先次序逐字一致。
        let batch_objects = required_array(batch, "objects")?;
        let mut fast_batch_ids: Option<std::collections::HashSet<&str>> = if mode.changes_only() {
            let mut seen = std::collections::HashSet::with_capacity(batch_objects.len());
            let mut all_ok = true;
            for record in batch_objects {
                let Some(id) = record.get("object_id").and_then(Value::as_str) else {
                    all_ok = false;
                    break;
                };
                if !seen.insert(id) {
                    all_ok = false;
                    break;
                }
                let (Some(stored), Some(raw_json)) =
                    (self.objects.get(id), self.raw_object_json.get(id))
                else {
                    all_ok = false;
                    break;
                };
                if !batch_record_matches_stored_active(
                    record,
                    stored.as_ref(),
                    raw_json,
                    self.active.get(id).map(std::sync::Arc::as_ref),
                    &delta["index_frontier"],
                ) {
                    all_ok = false;
                    break;
                }
            }
            all_ok.then_some(seen)
        } else {
            None
        };
        // changes_only 零克隆快路径：当全批次对象、本代生灭、Delta upserts/withdrawals/replaces
        // 全部严格匹配且无同代出生即撤回时，免除每代 `self.active.clone()`、`delta_next` BTreeMap 重建
        // 与 `index_born` 二次 `strict_json_eq`；任一条件不满足退回完整原慢路径，保持错误顺序与文案逐字一致。
        enum PendingActive {
            InPlace {
                births: Vec<(String, std::sync::Arc<Value>)>,
                deaths: Vec<String>,
            },
            Replaced(BTreeMap<String, std::sync::Arc<Value>>),
        }
        let fast_plan: Option<(PendingActive, Vec<Value>)> = if let Some(seen) =
            fast_batch_ids.as_ref()
        {
            (|| -> Option<(PendingActive, Vec<Value>)> {
                let delta_upserts = required_array(delta, "upserts").ok()?;
                let delta_withdrawals = required_array(delta, "withdrawals").ok()?;
                let mut births_out: Vec<(String, std::sync::Arc<Value>)> = Vec::new();
                let mut born_ids: std::collections::HashSet<String> =
                    std::collections::HashSet::new();
                if let Some(births) = self.births.get(&g) {
                    births_out.reserve(births.len());
                    born_ids.reserve(births.len());
                    for orig in births {
                        let mut o = orig.clone();
                        let already_active = o.as_object().is_some_and(|m| {
                            m.get("withdrawn_generation").is_some_and(Value::is_null)
                                && m.get("withdrawal_reason").is_some_and(Value::is_null)
                                && m.get("superseded_by").is_some_and(Value::is_null)
                                && m.get("lifecycle").and_then(Value::as_str) == Some("active")
                        });
                        if !already_active {
                            let value = std::sync::Arc::make_mut(&mut o);
                            for key in
                                ["withdrawn_generation", "withdrawal_reason", "superseded_by"]
                            {
                                value[key] = Value::Null;
                            }
                            value["lifecycle"] = json!("active");
                        }
                        let id = identity(&o, "objects").ok()?;
                        if self.active.contains_key(&id) || !born_ids.insert(id.clone()) {
                            return None;
                        }
                        births_out.push((id, o));
                    }
                }
                let mut dead_vec: Vec<String> = Vec::new();
                let mut dead_set: std::collections::HashSet<String> =
                    std::collections::HashSet::new();
                let mut withdrawals = Vec::new();
                let mut replaces = Vec::new();
                if let Some(deaths) = self.deaths.get(&g) {
                    dead_vec.reserve(deaths.len());
                    dead_set.reserve(deaths.len());
                    for o in deaths {
                        let id = identity(o, "objects").ok()?;
                        // 排除同代出生即撤回或不在既有活动集的撤回，统一交慢路径处理。
                        if !self.active.contains_key(&id)
                            || born_ids.contains(&id)
                            || !dead_set.insert(id.clone())
                        {
                            return None;
                        }
                        if number(o, "withdrawn_generation").ok()? != g
                            || number(o, "first_known_generation").ok()? > g
                        {
                            return None;
                        }
                        let reason = o["withdrawal_reason"].as_str()?;
                        withdrawals.push(tb02a::withdrawal(o, reason, o["superseded_by"].clone()));
                        if !o["superseded_by"].is_null() {
                            replaces.push(json!({
                                "old_object_id": o["object_id"],
                                "new_object_id": o["superseded_by"],
                            }));
                        }
                        dead_vec.push(id);
                    }
                }
                let mut delta_upsert_map: std::collections::HashMap<&str, &Value> =
                    std::collections::HashMap::with_capacity(delta_upserts.len());
                for o in delta_upserts {
                    let id = o.get("object_id").and_then(Value::as_str)?;
                    if self.active.contains_key(id) || delta_upsert_map.insert(id, o).is_some() {
                        return None;
                    }
                }
                if delta_upsert_map.len() != births_out.len() {
                    return None;
                }
                for (id, born) in &births_out {
                    let du = *delta_upsert_map.get(id.as_str())?;
                    if !strict_json_eq(du, born.as_ref()) {
                        return None;
                    }
                }
                let mut delta_wd_ids: std::collections::HashSet<&str> =
                    std::collections::HashSet::with_capacity(delta_withdrawals.len());
                for w in delta_withdrawals {
                    let id = w.get("object_id").and_then(Value::as_str)?;
                    if !self.active.contains_key(id)
                        || delta_upsert_map.contains_key(id)
                        || !delta_wd_ids.insert(id)
                    {
                        return None;
                    }
                }
                if delta_wd_ids.len() != dead_set.len()
                    || !delta_wd_ids.iter().all(|id| dead_set.contains(*id))
                {
                    return None;
                }
                let expected_active_len = self.active.len() + births_out.len() - dead_set.len();
                if seen.len() != expected_active_len
                    || !seen.iter().all(|id| {
                        !dead_set.contains(*id)
                            && (self.active.contains_key(*id) || born_ids.contains(*id))
                    })
                {
                    return None;
                }
                if !same_unique_keyed_objects_fast(&delta["withdrawals"], &withdrawals, "object_id")
                    || !same_unique_keyed_objects_fast(
                        &delta["replaces"],
                        &replaces,
                        "old_object_id",
                    )
                {
                    return None;
                }
                Some((
                    PendingActive::InPlace {
                        births: births_out,
                        deaths: dead_vec,
                    },
                    replaces,
                ))
            })()
        } else {
            None
        };

        let (pending_active, replaces) = if let Some(plan) = fast_plan {
            plan
        } else {
            let mut batch_next: Vec<Value> = if fast_batch_ids.is_none() {
                project_batch_objects(batch_objects, &self.active, &delta["index_frontier"])?
            } else {
                Vec::new()
            };

            // ② 新鲜独立索引的 born/death：完整 next active + 本代首次成员原记录。
            let mut index_next = self.active.clone();
            let mut index_born: Vec<std::sync::Arc<Value>> = Vec::new();
            if let Some(births) = self.births.remove(&g) {
                for mut o in births {
                    // 本代投影的**独占副本**：已在活跃初态时直接共享，避免无谓深拷贝整棵 JSON 树；
                    // 仅在后续代发生过撤回时 `make_mut` 剥离未来撤回元数据，绝不改动 objects/births 原件。
                    let already_active = o.as_object().is_some_and(|m| {
                        m.get("withdrawn_generation").is_some_and(Value::is_null)
                            && m.get("withdrawal_reason").is_some_and(Value::is_null)
                            && m.get("superseded_by").is_some_and(Value::is_null)
                            && m.get("lifecycle").and_then(Value::as_str) == Some("active")
                    });
                    if !already_active {
                        let value = std::sync::Arc::make_mut(&mut o);
                        for key in ["withdrawn_generation", "withdrawal_reason", "superseded_by"] {
                            value[key] = Value::Null;
                        }
                        value["lifecycle"] = json!("active");
                    }
                    index_born.push(o.clone());
                    if index_next.insert(identity(&o, "objects")?, o).is_some() {
                        return Err("StorageUnavailable：重复对象出生".into());
                    }
                }
            }
            let mut withdrawals = Vec::new();
            let mut replaces = Vec::new();
            for o in self.deaths.remove(&g).unwrap_or_default() {
                let id = identity(&o, "objects")?;
                if index_next.remove(&id).is_none() {
                    return Err("StorageUnavailable：撤回对象尚未出生".into());
                }
                // 撤回历史的完整记录必须在独立快照索引里闭合：撤回代即本代，首次获知不晚于撤回。
                if number(&o, "withdrawn_generation")? != g
                    || number(&o, "first_known_generation")? > g
                {
                    return Err("StorageUnavailable：撤回历史首次获知/撤回代不一致".into());
                }
                withdrawals.push(tb02a::withdrawal(
                    &o,
                    o["withdrawal_reason"]
                        .as_str()
                        .ok_or("StorageUnavailable：撤回原因缺失")?,
                    o["superseded_by"].clone(),
                ));
                if !o["superseded_by"].is_null() {
                    replaces.push(
                        json!({"old_object_id":o["object_id"],"new_object_id":o["superseded_by"]}),
                    );
                }
            }

            // ③ base active 应用本代 Delta：完整 next active。判据侧对「同一身份重复 upsert」与
            //    「无活动前件的撤回」一律拒绝，即 Delta 只能应用一次；消费侧重放的同一性质由
            //    「按身份 upsert + 撤回移动」（幂等）保证，见 base Snapshot + Delta 靶向用例。
            let mut delta_next: BTreeMap<&str, &Value> = self
                .active
                .iter()
                .map(|(k, v)| (k.as_str(), v.as_ref()))
                .collect();
            for o in required_array(delta, "upserts")? {
                let id = o["object_id"]
                    .as_str()
                    .ok_or("StorageUnavailable：索引身份缺失")?;
                match delta_next.get(id) {
                    None => {
                        delta_next.insert(id, o);
                    }
                    Some(old) if !mode.changes_only() => {
                        // 旧 full 域：完整活动集重发，既有身份必须逐字段一致（同 ID 异内容不得吞掉）。
                        if !strict_json_eq(old, o)
                            && canonical_json_legacy_projected(old)
                                != canonical_json_legacy_projected(o)
                        {
                            return Err(
                                "StorageUnavailable：Delta upsert 与既有活动身份内容不一致".into(),
                            );
                        }
                    }
                    Some(_) => return Err(
                        "StorageUnavailable：Delta upsert 覆盖既有活动身份（同 ID 异内容不得吞掉）"
                            .into(),
                    ),
                }
            }
            for w in required_array(delta, "withdrawals")? {
                let id = w["object_id"]
                    .as_str()
                    .ok_or("StorageUnavailable：Delta 撤回缺 object_id")?;
                if delta_next.remove(id).is_none() {
                    return Err("StorageUnavailable：Delta 撤回无活动前件".into());
                }
            }

            // 三方逐字段相等（不能只核其中两方，也不能只核活动集大小）。
            let delta_matches_index = delta_next.len() == index_next.len()
                && delta_next
                    .iter()
                    .zip(index_next.iter())
                    .all(|((k1, v1), (k2, v2))| {
                        *k1 == k2.as_str()
                            && (std::ptr::eq(*v1, v2.as_ref()) || strict_json_eq(v1, v2.as_ref()))
                    });
            let batch_matches_index = if let Some(seen) = fast_batch_ids.take() {
                seen.len() == index_next.len() && seen.iter().all(|id| index_next.contains_key(*id))
            } else {
                batch_next.len() == index_next.len() && {
                    let mut seen_ids = std::collections::HashSet::with_capacity(batch_next.len());
                    batch_next.iter().all(|wire| {
                        wire.is_object()
                            && wire
                                .get("object_id")
                                .and_then(Value::as_str)
                                .is_some_and(|id| {
                                    seen_ids.insert(id)
                                        && index_next.get(id).is_some_and(|idx| {
                                            idx.is_object() && strict_json_eq(idx.as_ref(), wire)
                                        })
                                })
                    })
                }
            };
            let normalized_batch_next =
                if batch_matches_index && delta_matches_index && mode.changes_only() {
                    drop(batch_next);
                    None
                } else {
                    if batch_next.is_empty() && !batch_objects.is_empty() {
                        batch_next = project_batch_objects(
                            batch_objects,
                            &self.active,
                            &delta["index_frontier"],
                        )?;
                    }
                    let actual = normalize_record_iter(
                        index_next.values().map(|v| v.as_ref()),
                        "objects/独立索引活动集",
                    )?;
                    let expected = normalize_record_iter(&batch_next, "objects/独立索引活动集")?;
                    compare_normalized_records(&actual, &expected, "objects/独立索引活动集")?;
                    drop(batch_next);
                    Some(expected)
                };
            if !delta_matches_index {
                let actual =
                    normalize_record_iter(delta_next.values().copied(), "objects/Delta活动集")?;
                compare_normalized_records(
                    &actual,
                    normalized_batch_next
                        .as_deref()
                        .expect("非快路径已完整规范化 batch_next"),
                    "objects/Delta活动集",
                )?;
            }
            if !same_unique_keyed_objects_fast(&delta["withdrawals"], &withdrawals, "object_id") {
                same_records_against_iter(&delta["withdrawals"], &withdrawals, "withdrawals")?;
            }
            if !same_unique_keyed_objects_fast(&delta["replaces"], &replaces, "old_object_id") {
                same_records_against_iter(&delta["replaces"], &replaces, "replaces")?;
            }
            if mode.changes_only() {
                if !same_unique_keyed_objects_fast(
                    &delta["upserts"],
                    index_born.iter().map(|v| v.as_ref()),
                    "object_id",
                ) {
                    same_records_against_iter(
                        &delta["upserts"],
                        index_born.iter().map(|v| v.as_ref()),
                        "upserts/本代首次",
                    )?;
                }
            } else {
                let actual = normalize_record_array(&delta["upserts"], "upserts/batch")?;
                compare_normalized_records(
                    &actual,
                    normalized_batch_next
                        .as_deref()
                        .expect("旧 full 域已完整规范化 batch_next"),
                    "upserts/batch",
                )?;
            }
            drop(normalized_batch_next);
            (PendingActive::Replaced(index_next), replaces)
        };

        // 三族：封存批次成员须有独立端点；changes-only 域另核 Delta 精确等于本代首次发布集。
        // changes_only 下封存批次 witnesses 优先零克隆直比独立索引，失配立即退回完整 project_witness_wire。
        let batch_witnesses_raw = required_array(batch, "witnesses")?;
        let batch_witnesses: Option<Vec<Value>> = if mode.changes_only()
            && self
                .witnesses
                .verify_batch_witnesses_fast(batch_witnesses_raw, g)
        {
            None
        } else {
            Some(
                batch_witnesses_raw
                    .iter()
                    .map(project_witness_wire)
                    .collect::<Result<Vec<_>, _>>()?,
            )
        };
        let batch_relations_raw = required_array(batch, "relations")?;
        let mut extra_relations: Vec<Value> = Vec::with_capacity(replaces.len());
        for r in &replaces {
            extra_relations.push(json!({"subject":r["new_object_id"],"relation_type":"replaces","object":r["old_object_id"]}));
        }
        let to = number(delta, "input_frontier")?;
        let end = usize::try_from(to.checked_add(1).ok_or("StorageUnavailable：前沿溢出")?)
            .map_err(|e| e.to_string())?;
        let raw = self
            .raw
            .get(..end)
            .ok_or("StorageUnavailable：批次前沿超过原始事实")?;
        let batch_raw = required_array(batch, "raw_events")?
            .iter()
            .map(project_raw_event_wire)
            .collect::<Result<Vec<_>, _>>()?;
        let raw_fast_equal = raw.len() == batch_raw.len() && {
            let mut seen_seqs = std::collections::HashSet::with_capacity(raw.len());
            raw.iter().zip(batch_raw.iter()).all(|(a, b)| {
                a.is_object()
                    && b.is_object()
                    && a.get("seq")
                        .and_then(Value::as_str)
                        .is_some_and(|seq| seen_seqs.insert(seq))
                    && strict_json_eq(a, b)
            })
        };
        if !raw_fast_equal {
            same_record_iters(raw, &batch_raw, "raw_history/batch")?;
        }
        let from =
            usize::try_from(number(&delta["seq_range"], "from")?).map_err(|e| e.to_string())?;
        let raw_added = raw.get(from..).ok_or("StorageUnavailable：raw区间反向")?;
        if !same_unique_keyed_objects_fast(&delta["raw_history_added"], raw_added, "seq") {
            same_records_against_iter(&delta["raw_history_added"], raw_added, "raw_history_added")?;
        }
        for e in raw {
            if let Some(sup) = e["supersedes_revision"].as_str() {
                extra_relations.push(json!({"subject":format!("{}@{}",e["identity_key"].as_str().unwrap_or(""),e["revision"].as_str().unwrap_or("")),"relation_type":"supersedes","object":format!("{}@{sup}",e["identity_key"].as_str().unwrap_or(""))}));
            }
        }
        // changes-only 域的三族 Delta 由下面 Family::verify 的「精确等于本代首次发布集」独立核定，
        // 不在此重述一遍完整集比较（那正是旧实现被取消的假定）。
        if !mode.changes_only() {
            same_records_against_iter(
                &delta["witnesses"],
                batch_witnesses
                    .as_deref()
                    .expect("非 changes_only 必已投影 batch_witnesses")
                    .iter(),
                "witnesses/batch",
            )?;
            same_records_against_iter(
                &delta["relations"],
                batch_relations_raw.iter().chain(extra_relations.iter()),
                "relations/batch",
            )?;
        }
        let mut observations = Vec::new();
        let mut first_observations = Vec::new();
        for ob in required_array(batch, "observations")? {
            let id = observation_id(ob);
            let (stored, _, born) = self
                .observations
                .records
                .get(&id)
                .ok_or("StorageUnavailable：观察没有独立端点")?;
            let original = match self.original_observations.entry(id) {
                std::collections::btree_map::Entry::Occupied(entry) => entry.get().clone(),
                std::collections::btree_map::Entry::Vacant(slot) => {
                    if *born != g || stored["batch_id"] != delta["index_frontier"] {
                        return Err("StorageUnavailable：观察首版批次/出生代不一致".into());
                    }
                    let mut first = ob.clone();
                    first["observation_id"] = json!(slot.key());
                    first["batch_id"] = delta["index_frontier"].clone();
                    let original = project_observation_wire(&first)?;
                    if !strict_json_eq(stored.as_ref(), &original) {
                        same_record_iters(
                            std::iter::once(stored.as_ref()),
                            std::iter::once(&original),
                            "observation/原封存首版",
                        )?;
                    }
                    slot.insert(std::sync::Arc::new(original)).clone()
                }
            };
            if *born == g {
                first_observations.push(original.clone());
            }
            observations.push(original);
        }
        if mode.changes_only() {
            if !same_unique_keyed_objects_fast(
                &delta["observations"],
                first_observations.iter().map(|v| v.as_ref()),
                "observation_id",
            ) {
                same_records_against_iter(
                    &delta["observations"],
                    first_observations.iter().map(|v| v.as_ref()),
                    "observations/本代首次",
                )?;
            }
        } else {
            same_records_against_iter(
                &delta["observations"],
                observations.iter().map(|v| v.as_ref()),
                "observations/首版",
            )?;
        }
        match &batch_witnesses {
            None => self.witnesses.verify_delta_only_changes_only(delta, g)?,
            Some(projected) => self.witnesses.verify(delta, g, mode, projected.iter())?,
        }
        self.relations.verify(
            delta,
            g,
            mode,
            batch_relations_raw.iter().chain(extra_relations.iter()),
        )?;
        self.observations
            .verify(delta, g, mode, observations.iter().map(|v| v.as_ref()))?;
        match pending_active {
            PendingActive::InPlace { births, deaths } => {
                self.births.remove(&g);
                self.deaths.remove(&g);
                for id in deaths {
                    self.active.remove(&id);
                }
                for (id, o) in births {
                    self.active.insert(id, o);
                }
            }
            PendingActive::Replaced(index_next) => {
                self.active = index_next;
            }
        }
        Ok(())
    }
    pub(super) fn finish(&mut self) -> Result<(), String> {
        if !self.births.is_empty() || !self.deaths.is_empty() {
            return Err("StorageUnavailable：对象生灭代不可达".into());
        }
        self.witnesses.finish()?;
        self.relations.finish()?;
        self.observations.finish()?;
        self.raw_object_json = std::collections::HashMap::new();
        Ok(())
    }
}

#[path = "audit/mixed_profile.rs"]
pub(crate) mod mixed_profile;

#[cfg(all(
    test,
    not(feature = "s_lock_subset_testonly"),
    not(feature = "s_native_delta_subset_testonly")
))]
mod resume_tests {
    use super::*;

    fn walk_with_observation_detail(detail: Value) -> AuditWalk {
        let mut observations = Family {
            name: "observations",
            records: BTreeMap::new(),
            born: BTreeMap::new(),
            seen: BTreeSet::new(),
        };
        let record = std::sync::Arc::new(json!({
            "observation_id": "ob-1",
            "batch_id": "b-1",
            "kind": "diag",
            "window_start": null,
            "window_mid": null,
            "window_end": null,
            "reason": "signed-zero",
            "detail": detail,
        }));
        observations
            .records
            .insert("ob-1".into(), (record, std::sync::OnceLock::new(), 1));
        observations
            .born
            .entry(1)
            .or_default()
            .insert("ob-1".into());
        AuditWalk {
            active: BTreeMap::new(),
            births: BTreeMap::new(),
            deaths: BTreeMap::new(),
            witnesses: Family {
                name: "witnesses",
                records: BTreeMap::new(),
                born: BTreeMap::new(),
                seen: BTreeSet::new(),
            },
            relations: Family {
                name: "relations",
                records: BTreeMap::new(),
                born: BTreeMap::new(),
                seen: BTreeSet::new(),
            },
            observations,
            original_observations: BTreeMap::new(),
            raw: Vec::new(),
            objects: BTreeMap::new(),
            raw_object_json: std::collections::HashMap::new(),
        }
    }

    #[test]
    fn resume_from_rejects_signed_zero_observation_detail_change() {
        let old = walk_with_observation_detail(json!({ "n": -0.0 }));
        let mut same = walk_with_observation_detail(json!({ "n": -0.0 }));
        let mut changed = walk_with_observation_detail(json!({ "n": 0.0 }));
        assert!(same.resume_from(&old, 1));
        assert!(!changed.resume_from(&old, 1));
    }

    #[test]
    fn batch_record_fast_match_rejects_mismatches_and_preserves_wire_validation() {
        let raw_typed = [
            r#"{"k":"v"}"#.to_string(),
            r#"[{"merged_index":1}]"#.to_string(),
            r#"[0]"#.to_string(),
        ];
        let typed_record = json!({
            "object_id": "obj-1",
            "object_revision": 1,
            "kind": "CC-004.inclusion_step",
            "batch_id": "batch-cur",
            "fact_key": "fk-1",
            "payload_json": raw_typed[0],
            "input_refs_json": raw_typed[1],
            "source_coords_json": raw_typed[2],
            "first_known_generation": 1,
            "first_known_cut": "cut-1",
            "published_generation": 1,
            "withdrawn_generation": null,
            "withdrawal_reason": null,
            "superseded_by": null,
        });
        let stored_typed = json!({
            "object_id": "obj-1",
            "object_revision": "1",
            "kind": "CC-004.inclusion_step",
            "batch_id": "batch-1",
            "fact_key": "fk-1",
            "payload": {"k": "v"},
            "input_refs": [{"merged_index": 1}],
            "source_coords": [0],
            "first_known_generation": "1",
            "first_known_cut": "cut-1",
            "published_generation": "1",
            "withdrawn_generation": null,
            "withdrawal_reason": null,
            "superseded_by": null,
            "lifecycle": "active",
        });
        let delta_batch = json!("batch-1");
        assert!(batch_record_matches_stored_active(
            &typed_record,
            &stored_typed,
            &raw_typed,
            None,
            &delta_batch
        ));
        // 既有 old 覆盖首次元数据：合法 record 命中快路径；非整数代号必须回退慢路径触发校验错误。
        let mut carried = typed_record.clone();
        carried["first_known_generation"] = json!(2);
        carried["published_generation"] = json!(2);
        assert!(batch_record_matches_stored_active(
            &carried,
            &stored_typed,
            &raw_typed,
            Some(&stored_typed),
            &json!("batch-2")
        ));
        let mut bad_int = carried.clone();
        bad_int["first_known_generation"] = json!("not-an-int");
        assert!(!batch_record_matches_stored_active(
            &bad_int,
            &stored_typed,
            &raw_typed,
            Some(&stored_typed),
            &json!("batch-2")
        ));
        // 篡改 payload_json 必须回退。
        let mut tampered_payload = typed_record.clone();
        tampered_payload["payload_json"] = json!(r#"{"k":"x"}"#);
        assert!(!batch_record_matches_stored_active(
            &tampered_payload,
            &stored_typed,
            &raw_typed,
            None,
            &delta_batch
        ));
        // shape 对象混入 fact_key: null 导致 typed() 失配，必须回退。
        let raw_shape = [
            r#"[]"#.to_string(),
            r#"[]"#.to_string(),
            r#"[]"#.to_string(),
        ];
        let shape_stored = json!({
            "object_id": "shape-1",
            "object_revision": "1",
            "kind": "CC-006.local_shape",
            "batch_id": "batch-1",
            "branch": "up",
            "dir_ab": "up",
            "dir_bc": "down",
            "window_start": "0",
            "window_mid": "1",
            "window_end": "2",
            "comparisons": [],
            "input_refs": [],
            "source_coords": [],
            "first_known_generation": "1",
            "first_known_cut": "cut-1",
            "published_generation": "1",
            "withdrawn_generation": null,
            "withdrawal_reason": null,
            "superseded_by": null,
            "lifecycle": "active",
        });
        let mut shape_record = json!({
            "object_id": "shape-1",
            "object_revision": 1,
            "kind": "CC-006.local_shape",
            "branch": "up",
            "dir_ab": "up",
            "dir_bc": "down",
            "window_start": 0,
            "window_mid": 1,
            "window_end": 2,
            "comparisons_json": "[]",
            "input_refs_json": "[]",
            "source_coords_json": "[]",
            "first_known_generation": 1,
            "first_known_cut": "cut-1",
            "published_generation": 1,
        });
        assert!(batch_record_matches_stored_active(
            &shape_record,
            &shape_stored,
            &raw_shape,
            None,
            &delta_batch
        ));
        shape_record["fact_key"] = Value::Null;
        assert!(!batch_record_matches_stored_active(
            &shape_record,
            &shape_stored,
            &raw_shape,
            None,
            &delta_batch
        ));
    }

    #[test]
    fn resume_from_clears_raw_object_json_so_signed_zero_shape_mismatch_is_still_rejected() {
        let make_shape_stored = |d: f64| {
            std::sync::Arc::new(json!({
                "object_id": "shape-1",
                "object_revision": "1",
                "kind": "CC-006.local_shape",
                "batch_id": "batch-1",
                "branch": "up",
                "dir_ab": "up",
                "dir_bc": "down",
                "window_start": "0",
                "window_mid": "1",
                "window_end": "2",
                "comparisons": [{"d": d}],
                "input_refs": [],
                "source_coords": [],
                "first_known_generation": "1",
                "first_known_cut": "cut-1",
                "published_generation": "1",
                "withdrawn_generation": null,
                "withdrawal_reason": null,
                "superseded_by": null,
                "lifecycle": "active",
            }))
        };
        let empty_family = |name: &'static str| Family {
            name,
            records: BTreeMap::new(),
            born: BTreeMap::new(),
            seen: BTreeSet::new(),
        };
        let old_shape = make_shape_stored(-0.0);
        let mut old_active = BTreeMap::new();
        old_active.insert("shape-1".to_string(), old_shape.clone());
        let mut old_objects = BTreeMap::new();
        old_objects.insert("shape-1".to_string(), old_shape);
        let old = AuditWalk {
            active: old_active,
            births: BTreeMap::new(),
            deaths: BTreeMap::new(),
            witnesses: empty_family("witnesses"),
            relations: empty_family("relations"),
            observations: empty_family("observations"),
            original_observations: BTreeMap::new(),
            raw: Vec::new(),
            objects: old_objects,
            raw_object_json: std::collections::HashMap::new(),
        };

        let fresh_shape = make_shape_stored(0.0);
        let mut fresh_objects = BTreeMap::new();
        fresh_objects.insert("shape-1".to_string(), fresh_shape);
        let mut fresh_raw = std::collections::HashMap::new();
        fresh_raw.insert(
            "shape-1".to_string(),
            [
                r#"[{"d":0.0}]"#.to_string(),
                "[]".to_string(),
                "[]".to_string(),
            ],
        );
        let mut fresh = AuditWalk {
            active: BTreeMap::new(),
            births: BTreeMap::new(),
            deaths: BTreeMap::new(),
            witnesses: empty_family("witnesses"),
            relations: empty_family("relations"),
            observations: empty_family("observations"),
            original_observations: BTreeMap::new(),
            raw: Vec::new(),
            objects: fresh_objects,
            raw_object_json: fresh_raw,
        };
        assert!(fresh.resume_from(&old, 1));
        assert!(fresh.raw_object_json.is_empty());

        let scope = json!({"structure": "CompleteCut", "economic": "not_started"});
        let delta = json!({
            "index_frontier": "batch-2",
            "next_cut": "cut-2",
            "input_frontier": "-1",
            "catalog_run_status": "run",
            "seq_range": {"from": "0", "to": "-1"},
            "upserts": [],
            "withdrawals": [],
            "replaces": [],
            "witnesses": [],
            "relations": [],
            "observations": [],
            "raw_history_added": [],
            "catalog_evidence": {
                "scope": scope,
                "profile_id": "test-profile",
                "profile_hash": "h",
                "rule_revision": "r1",
                "batch_id": "batch-2",
                "structure_cut": "cut-2",
                "classified_objects": 1,
                "windows_total": 0,
                "merged_bars": 0,
                "effective_source_positions": 0,
                "withdrawals": 0,
                "replaces": 0,
                "insufficient_knowledge": 0,
                "domain_not_satisfied": 0,
            },
        });
        let batch = json!({
            "batch_id": "batch-2",
            "scope": {"structure": "CompleteCut", "economic": "not_started"},
            "profile_id": "test-profile",
            "profile_hash": "h",
            "rule_revision": "r1",
            "objects": [{
                "object_id": "shape-1",
                "object_revision": 1,
                "kind": "CC-006.local_shape",
                "branch": "up",
                "dir_ab": "up",
                "dir_bc": "down",
                "window_start": 0,
                "window_mid": 1,
                "window_end": 2,
                "comparisons_json": r#"[{"d":0.0}]"#,
                "input_refs_json": "[]",
                "source_coords_json": "[]",
                "first_known_generation": 1,
                "first_known_cut": "cut-1",
                "published_generation": 1,
            }],
            "witnesses": [],
            "relations": [],
            "observations": [],
            "raw_events": [],
            "catalog_evidence": {},
        });
        let err = fresh
            .verify(&delta, 2, &batch, delta_storage::Mode::ChangesOnly)
            .expect_err("resumed -0.0 active object must reject 0.0 batch record");
        assert!(err.contains("objects/独立索引活动集"), "{err}");
    }

    #[test]
    fn same_unique_keyed_objects_fast_rejects_signed_zero_duplicates_and_non_objects() {
        let a = json!({"object_id": "o1", "v": -0.0});
        let b = json!({"object_id": "o1", "v": 0.0});
        let c = json!({"object_id": "o2", "v": 1});
        assert!(same_unique_keyed_objects_fast(
            &json!([]),
            std::iter::empty::<&Value>(),
            "object_id"
        ));
        assert!(same_unique_keyed_objects_fast(
            &json!([c, a]),
            [&a, &c],
            "object_id"
        ));
        // -0.0 vs 0.0 必须拒绝，退回慢路径。
        assert!(!same_unique_keyed_objects_fast(
            &json!([a]),
            [&b],
            "object_id"
        ));
        // 重复键或非对象成员必须拒绝，退回慢路径保原有报错。
        assert!(!same_unique_keyed_objects_fast(
            &json!([a, a]),
            [&a, &a],
            "object_id"
        ));
        assert!(!same_unique_keyed_objects_fast(
            &json!([1]),
            [&json!(1)],
            "object_id"
        ));
    }

    #[test]
    fn witness_matches_stored_matches_project_witness_wire_and_rejects_drift() {
        let raw_tb02a = json!({
            "witness_id": "wit-1",
            "object_id": "obj-1",
            "slot": 0,
            "merged_source_index": 5,
            "merged_high": "100",
            "merged_low": "90",
            "merged_open": "95",
            "merged_close": "98",
            "raw_bars": [{
                "schema_revision": tb02a::RAW_SCHEMA,
                "seq": 5,
                "revision": 2,
                "supersedes_revision": 1,
                "price": "98",
                "open": "95",
                "high": "100",
                "low": "90",
                "close": "98",
            }],
        });
        let stored_tb02a = project_witness_wire(&raw_tb02a).unwrap();
        assert!(witness_matches_stored(&raw_tb02a, &stored_tb02a));

        let mut bad_sup = raw_tb02a.clone();
        bad_sup["raw_bars"][0]["supersedes_revision"] = json!("1");
        assert!(!witness_matches_stored(&bad_sup, &stored_tb02a));

        let mut bad_slot = raw_tb02a.clone();
        bad_slot["slot"] = json!(1);
        assert!(!witness_matches_stored(&bad_slot, &stored_tb02a));

        let raw_legacy = json!({
            "witness_id": "wit-2",
            "object_id": "obj-2",
            "slot": 2,
            "merged_source_index": 7,
            "merged_high": "10",
            "merged_low": "9",
            "merged_open": "9",
            "merged_close": "10",
            "raw_bars": [{
                "seq": 7,
                "revision": 1,
                "supersedes_revision": null,
                "price": "10",
            }],
        });
        let stored_legacy = project_witness_wire(&raw_legacy).unwrap();
        assert!(witness_matches_stored(&raw_legacy, &stored_legacy));
        assert!(!witness_matches_stored(&raw_legacy, &stored_tb02a));
    }
}
