//! s-content 路径定位与本批占位（0x08）定点替换（#1394 采纳 C §5.4/§5.6）。
//!
//! 规范正本：`.chanlun/review-results/issue1394-content-v3-20260916/APPROVED-SOURCE.md`
//! §5.4（S 发布清单与无循环派生）与 §5.6（片段、证明和有界完整读取）。
//!
//! **这是低层算子，不是任命书，也不是 publish-valid 证明**：本模块只做两件事——
//! ① 按 §5.6 的 path 形状（field / index / json_text）从给定根定位到目标值；
//! ② 只把**已定位的真实 0x08 空 body 占位**替换成本批 `batch3-` 值，并重写该路径的
//! 标量与祖先节点。
//!
//! 哪些位置「允许」出现本批占位（本批新生对象的 batch_id、本批首次观察的 batch_id、
//! catalog_evidence.batch_id、当前发布的 index_frontier 及其嵌套副本）由调用方凭
//! 独立出生／首次观察／代号／当前批次上下文逐项证明；本模块**不判断位置语义**，也不读取
//! manifest 的 batch_id 配方。写成功**不等于** publish 通过：调用方仍须对被替换后的根做
//! 完整闭包核验（`verify_template`）与跨根绑定核对，并按 §5.4 保证 0x08 不从最终公开逻辑值
//! 泄漏。
//!
//! 读写纪律（照实）：
//! - 每个读到的节点都按 F(tag, body) 重算摘要（`read_checked`）：缺节点、换字节即拒绝；
//!   根还逐项对 `ContentRef` 的 kind / extent / format / root 文本；
//! - 只沿路径触碰 O(树深 + 步骤数) 的节点：数组按 §5.2 的 k 规则下行，对象按 UTF-8 键序
//!   二分下行（每层用左右子树边界键核一遍规范键序，O(树深²) 读，仍与逻辑叶数无关）；
//!   普通定位不物化完整逻辑值；私有完整 root[] 枚举只收集成员 ContentRef，
//!   不按声明长度预分配，也不递归；
//! - 对象字段查找只读字段节点（0x14，64 字节 body）与键的字节块，不展开字段值子图；
//! - 替换只重写路径上的标量与祖先，共享子树（同摘要）逐位保留：未指定路径的节点摘要不变，
//!   旧根与其闭包不被改动；
//! - 替换先做只读通过（含目标形状与 batch_id 校验），通过后才写；拒绝时不写任何节点；
//! - 写面无事务：中途 `put` 失败可能留下**内容合法但未被引用**的节点，由调用方的存储策略清理。
//! - json_text 是**有上下文**的：经 `{json_text: true}` 进入后，其内部任意深度的值节点都不准
//!   再出现 0x07／0x08（与 `verify` 的 JsonInner 上下文同口径），本模块逐跳拒绝。
//!
//! 核验阶段（发布链里要分清）：
//! - `verify_template` 只是**中间态**核验：模板上下文仍允许 0x08，通过不等于可发布；
//! - 凡进入公开逻辑值的根（实际 snapshot／Delta／Q 投影／E-B 对象摘要等）最终必须以
//!   `verify`（Public 上下文）通过——0x08 不得从最终公开逻辑值泄漏。本模块只做定点替换，
//!   这次上下文切换与跨根绑定判断不在本模块内。
//!
//! 本模块不覆盖：Q 的 wire／分页／证明／资源计费（§5.6.1）、跨会话锚定与 Incomplete 语义、
//! 旧新 crosswalk。也不解析 transport 里的 path 文本：`{index: 规范非负整数文本}` 的解析与
//! 溢出拒绝在调用方（编码面已有 `parse_root`/`checked_frame_len` 同类判据）。

use super::ref_owner::RefOutput;
use super::{
    be_u64, body_shape_error, byte_chunk_shape_error, byte_extent_error, checked_frame_len, code,
    digest_at, frame, framed_len, header_extent, is_sequence_tag, length_overflow_error,
    root_string, sequence_shape_error, split_index, tag, unsupported_value_tag_error,
    write_string_node, CodecContext, CodecError, CodecFields, ContentRef, Kind, LeafIter,
    NodeDigest, NodeSource, NodeStore, VerifierBody, WorkVec, CHUNK_BYTES, MAX_FRAME_LEN,
};
use super::{OwnedRefFields, RefOwner, RefView};
use std::cmp::Ordering;

fn native_reference<R: RefOutput>(
    source: &CodecContext<'_, '_>,
    kind: Kind,
    digest: NodeDigest,
    extent: Option<u64>,
) -> Result<R, CodecError> {
    let permit = if R::NATIVE_HEAP == 0 {
        None
    } else {
        source.reserve_native(R::NATIVE_HEAP)?
    };
    if permit.is_some() && !R::RETAINS_NATIVE {
        return Err(CodecError::scratch(
            super::capture_allocation::scratch::ScratchFailure::Ledger,
        ));
    }
    let reference = R::from_checked(kind, digest, extent);
    reference.with_native_permit(permit)
}

/// 本模块的稳定拒绝码（与 §5.1–5.3 的 content codec 码互不冲突）。
pub mod path_code {
    /// 对象里没有该字段（规范键序里不存在该键）。
    pub const PATH_FIELD_MISSING: &str = "path_field_missing";
    /// 数组下标越界：`index` 不小于该数组声明的元素数。
    pub const PATH_INDEX_RANGE: &str = "path_index_out_of_range";
    /// 步骤类型与当前节点类型不符（field 非对象／index 非数组／json_text 非文本视图）。
    pub const PATH_STEP_KIND: &str = "path_step_kind";
    /// 替换路径不允许进入 json_text 文本视图（§5.4：文本视图内部不得有占位）。
    pub const PATH_JSON_TEXT: &str = "path_json_text_forbidden";
    /// batch_id 不是 §5.3 的 `batch3-` + 64 位小写十六进制。
    pub const BATCH_ID: &str = "batch_id";
}

/// §5.6 的有序路径步骤；每步只取一种 exact 形状。
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PathStep {
    /// `{field: UTF-8字段名}`：进入对象字段。
    Field(String),
    /// `{index: 规范非负整数}`：取数组元素（调用方负责 transport 文本的规范解析）。
    Index(u64),
    /// `{json_text: true}`：进入 §5.2 的明确 JSON 文本视图（内部值仍要显式路径）。
    JsonText,
}

/// 借用步骤只改变所有者表示；导航、类型与 JsonInner 判据仍由同一 navigate 核执行。
#[derive(Clone, Copy, Debug)]
pub enum PathStepView<'a> {
    Field(&'a str),
    Index(u64),
    JsonText,
}
pub trait PathView {
    fn len(&self) -> usize;
    fn step(&self, index: usize) -> Option<PathStepView<'_>>;
    /// 普通公开source的既有路径回调保持原prefix；Closed borrowed路径不擦除成String。
    fn plain_prefix(&self, _end: usize) -> Option<&[PathStep]> {
        None
    }
}
impl PathView for [PathStep] {
    fn len(&self) -> usize {
        self.len()
    }
    fn step(&self, index: usize) -> Option<PathStepView<'_>> {
        self.get(index).map(|step| match step {
            PathStep::Field(s) => PathStepView::Field(s),
            PathStep::Index(i) => PathStepView::Index(*i),
            PathStep::JsonText => PathStepView::JsonText,
        })
    }
    fn plain_prefix(&self, end: usize) -> Option<&[PathStep]> {
        self.get(..end)
    }
}
impl PathView for &[PathStep] {
    fn len(&self) -> usize {
        (*self).len()
    }
    fn step(&self, index: usize) -> Option<PathStepView<'_>> {
        (*self).step(index)
    }
    fn plain_prefix(&self, end: usize) -> Option<&[PathStep]> {
        (*self).plain_prefix(end)
    }
}
impl<const N: usize> PathView for [PathStep; N] {
    fn len(&self) -> usize {
        N
    }
    fn step(&self, index: usize) -> Option<PathStepView<'_>> {
        self.as_slice().step(index)
    }
    fn plain_prefix(&self, end: usize) -> Option<&[PathStep]> {
        self.as_slice().plain_prefix(end)
    }
}
/// 保留原请求路径，不为每个Fragment item复制整份字段文本。
pub struct ExtendedPath<'a> {
    pub base: &'a dyn PathView,
    pub last: PathStepView<'a>,
}
impl PathView for ExtendedPath<'_> {
    fn len(&self) -> usize {
        self.base.len() + 1
    }
    fn step(&self, index: usize) -> Option<PathStepView<'_>> {
        if index == self.base.len() {
            Some(self.last)
        } else {
            self.base.step(index)
        }
    }
    fn plain_prefix(&self, end: usize) -> Option<&[PathStep]> {
        if end <= self.base.len() {
            self.base.plain_prefix(end)
        } else {
            None
        }
    }
}

/// 按 §5.6 的 path 从 `reference` 指出的根定位目标值。
///
/// 返回的目标 `ContentRef` 由**实际节点**的 tag/body 决定（kind、extent、root 逐项重算）；
/// 根另核调用方声明的四字段。只核路径触碰到的节点与序列形状：**不是全闭包核验**，
/// 也不是 publish-valid 证明（同 `content_ref_of` 的口径）。
pub(super) fn lookup_path_ctx(
    source: &mut CodecContext<'_, '_>,
    reference: &ContentRef,
    path: &[PathStep],
) -> Result<ContentRef, CodecError> {
    lookup_path_output(source, reference.into(), path)
}
pub(super) fn lookup_path_owned_ctx(
    source: &mut super::ClosedCapturedOwner<'_>,
    reference: RefView<'_>,
    path: &[PathStep],
) -> Result<RefOwner, CodecError> {
    lookup_path_output(&mut CodecContext::Closed(source), reference, path)
}
pub(super) fn lookup_path_output<R: RefOutput>(
    source: &mut CodecContext<'_, '_>,
    reference: RefView<'_>,
    path: &[PathStep],
) -> Result<R, CodecError> {
    lookup_path_view_output(source, reference, &path, false)
}
pub(super) fn lookup_path_view_output<R: RefOutput>(
    source: &mut CodecContext<'_, '_>,
    reference: RefView<'_>,
    path: &dyn PathView,
    forbid_json_text: bool,
) -> Result<R, CodecError> {
    let operation_work = source.work_budget();
    let operation_result = lookup_path_view_output_inner(source, reference, path, forbid_json_text);
    if let Some(work) = operation_work {
        work.observe(&operation_result);
    }
    operation_result
}
fn lookup_path_view_output_inner<R: RefOutput>(
    source: &mut CodecContext<'_, '_>,
    reference: RefView<'_>,
    path: &dyn PathView,
    forbid_json_text: bool,
) -> Result<R, CodecError> {
    let descent = navigate_path_view_mode(source, reference, path, forbid_json_text, false)?;
    let kind =
        Kind::from_tag(descent.tag).ok_or_else(|| unsupported_value_tag_error(descent.tag))?;
    let extent = header_extent(descent.tag, &descent.body)?;
    native_reference(source, kind, descent.digest, extent)
}

/// 单层可选字段仍使用相同键序搜索核；不存在是正常值，真实错误照常结束工作域。
pub(super) fn lookup_optional_field_output<R: RefOutput>(
    source: &mut CodecContext<'_, '_>,
    reference: RefView<'_>,
    name: &str,
) -> Result<Option<R>, CodecError> {
    let work = source.work_budget();
    let result = (|| {
        let root = navigate_path_view_mode(source, reference, &[], false, false)?;
        if root.tag != tag::OBJECT {
            return Err(step_kind_error("field", "0x06 对象", root.tag));
        }
        let declared = framed_len(&root.body, "对象")?;
        let fields = digest_at(&root.body, 8);
        let Some((_, _, value)) = find_field_optional_mode(source, &fields, declared, name, false)?
        else {
            return Ok(None);
        };
        let (tag, body) = read_value_node(source, &value, false)?;
        let kind = Kind::from_tag(tag).ok_or_else(|| unsupported_value_tag_error(tag))?;
        native_reference(source, kind, value, header_extent(tag, &body)?).map(Some)
    })();
    if let Some(work) = work {
        work.observe(&result);
    }
    result
}

pub fn lookup_optional_field_refview(
    source: &mut dyn NodeSource,
    reference: RefView<'_>,
    name: &str,
) -> Result<Option<ContentRef>, CodecError> {
    lookup_optional_field_output(&mut CodecContext::Source(source), reference, name)
}

/// 私有审计用的完整 root[] 枚举（#1394）：与旧逐 Index 的 Value 角色一致。
/// 每个逻辑序列位置核 count/k、每个实际读取核本次 F；同摘要的重复位置仍逐次读。
/// 栈只保存摘要、期望数量和基准位置，不保存 body、不跨调用复用、不展开成员子图。
/// Ref 不携带 JsonInner 上下文：此口不接完整 path，也不代替上层 public/template verify。
/// 调用方只可在明确的完整审计 BudgetNone 分支启用；Some/fragment 保留原读取门序。
#[doc(hidden)]
pub(super) fn lookup_array_items_ctx(
    source: &mut CodecContext<'_, '_>,
    reference: &ContentRef,
) -> Result<WorkVec<ContentRef>, CodecError> {
    lookup_array_output(source, reference.into())
}
pub(super) fn lookup_array_items_owned_ctx(
    source: &mut super::ClosedCapturedOwner<'_>,
    reference: RefView<'_>,
) -> Result<WorkVec<RefOwner>, CodecError> {
    lookup_array_output(&mut CodecContext::Closed(source), reference)
}
pub(super) fn lookup_array_output<R: RefOutput>(
    source: &mut CodecContext<'_, '_>,
    reference: RefView<'_>,
) -> Result<WorkVec<R>, CodecError> {
    let operation_work = source.work_budget();
    let operation_result = lookup_array_output_inner(source, reference);
    if let Some(work) = operation_work {
        work.observe(&operation_result);
    }
    operation_result
}
fn lookup_array_output_inner<R: RefOutput>(
    source: &mut CodecContext<'_, '_>,
    reference: RefView<'_>,
) -> Result<WorkVec<R>, CodecError> {
    let (count, root) = {
        let node = navigate_view(source, reference, &[], false)?;
        if node.tag != tag::ARRAY {
            return Err(step_kind_error("完整数组", "0x05 数组", node.tag));
        }
        (framed_len(&node.body, "数组")?, digest_at(&node.body, 8))
    };
    let budget = source.work_budget();
    let mut stack = WorkVec::with_work_capacity(1, budget.as_ref())?;
    stack.push((root, count, 0u64))?;
    let mut result = WorkVec::new(source.budget().as_ref());
    while let Some((digest, count, base_index)) = stack.pop() {
        match read_seq_node(source, &digest, count)? {
            SeqNode::Empty => {}
            SeqNode::Branch { k, left, right } => {
                // 两侧实际出栈时各核期望数量；完整遍历不为每个 item 重读共同祖先。
                stack.push((right, count - k, base_index + k))?;
                stack.push((left, k, base_index))?;
            }
            SeqNode::Leaf(value) => {
                source.before_path_index(&[], base_index)?;
                let (kind, extent) = source.with_read_slice(&value, |t, body| {
                    // 保留 descend_seq 的 M 叶拒绝码；其它内部节点沿旧 Value 角色拒绝。
                    if is_sequence_tag(t) {
                        return Err(sequence_shape_error(format!(
                            "元素序列的叶不能又是序列节点（tag={t:02x}）"
                        )));
                    }
                    let kind = Kind::from_tag(t).ok_or_else(|| unsupported_value_tag_error(t))?;
                    let extent = header_extent(t, body)?;
                    Ok((kind, extent))
                })?;
                if R::RETAINS_NATIVE {
                    source.native_vec_room(&mut result, 1)?;
                } else {
                    source.plain_vec_room(&mut result, 1)?;
                }
                result.push(native_reference(source, kind, value, extent)?)?;
            }
        }
    }
    Ok(result)
}

/// 在一次规范序列遍历中读取固定 exact 字段集。各键按 UTF-8 字节顺序逐字对拍，
/// 根的四字段、每层 k 分解、字段节点及值头均沿既有判据核验；不展开值的子图。
/// 只按调用方字段清单分配，不按来源声明长度分配；结果不跨调用缓存。
/// 本口不代替全闭包或字段业务语义核验。
pub(super) fn lookup_object_fields_ctx(
    source: &mut CodecContext<'_, '_>,
    reference: &ContentRef,
    names: &[&str],
) -> Result<CodecFields, CodecError> {
    object_fields(source, reference, names, true)
}

/// 一次遍历对象字段序列，取出指定的小字段集合。其它字段保留但不展开其值。
/// 返回规模只由请求字段清单决定；这不是 exact schema 或完整闭包证明。
pub(super) fn lookup_object_fields_subset_ctx(
    source: &mut CodecContext<'_, '_>,
    reference: &ContentRef,
    names: &[&str],
) -> Result<CodecFields, CodecError> {
    object_fields(source, reference, names, false)
}

pub(super) fn lookup_object_fields_owned_ctx<'names>(
    source: &mut super::ClosedCapturedOwner<'_>,
    reference: RefView<'_>,
    names: &[&'names str],
    exact: bool,
) -> Result<OwnedRefFields<'names>, CodecError> {
    object_fields_output(&mut CodecContext::Closed(source), reference, names, exact)
}
/// 固定业务 schema 的调用局部结果；字段名借用，引用为无堆 RefOwner。
/// 仅改变结果表示，不携带闭包/事务资格，不得作为跨代成功缓存。
#[doc(hidden)]
pub struct FixedFields<'names> {
    entries: [Option<(&'names str, RefOwner)>; 15],
    len: usize,
}
impl FixedFields<'_> {
    pub fn get(&self, name: &str) -> Option<&RefOwner> {
        self.entries[..self.len].iter().find_map(|entry| {
            entry
                .as_ref()
                .filter(|(key, _)| *key == name)
                .map(|(_, r)| r)
        })
    }
    pub fn get_required(&self, name: &str) -> Result<&RefOwner, CodecError> {
        self.get(name).ok_or_else(|| field_missing_error(name))
    }
    pub fn len(&self) -> usize {
        self.len
    }
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}
impl<'names> FieldOutput<'names> for FixedFields<'names> {
    type Reference = RefOwner;
    fn new(_: Option<&super::capture_allocation::OwnedBudget>) -> Result<Self, CodecError> {
        Ok(Self {
            entries: [None; 15],
            len: 0,
        })
    }
    fn append(&mut self, name: &'names str, reference: RefOwner) -> Result<(), CodecError> {
        if self.len == self.entries.len() {
            return Err(sequence_shape_error("固定字段结果超过15字段"));
        }
        if self.len > 0 && self.entries[self.len - 1].as_ref().unwrap().0 >= name {
            return Err(CodecError::static_detail(
                code::OBJECT_KEY_ORDER,
                "codec字段结果追加必须严格既有canonical序",
            ));
        }
        self.entries[self.len] = Some((name, reference));
        self.len += 1;
        Ok(())
    }
}
/// 复用同一个 exact 字段判据，只把结果保存于最多15个栈槽。
/// 上界在任何来源读取前检查；既有 keys/DFS 瞬态工作集未更换或冒称 Owned。
#[doc(hidden)]
pub fn lookup_object_fields_fixed<'names>(
    source: &mut dyn NodeSource,
    reference: RefView<'_>,
    names: &[&'names str],
) -> Result<FixedFields<'names>, CodecError> {
    if names.len() > 15 {
        return Err(sequence_shape_error("固定字段结果超过15字段"));
    }
    object_fields_output(&mut CodecContext::Source(source), reference, names, true)
}

/// 仅用于按调用方原有顺序读取metadata：缺字段不在扫描顺序提前报错。
/// 不授予exact schema资格；调用方仍须在原晚核验点另跑exact入口。
struct MetadataFixedFields<'names>(FixedFields<'names>);
impl<'names> FieldOutput<'names> for MetadataFixedFields<'names> {
    const DEFER_MISSING: bool = true;
    type Reference = RefOwner;
    fn new(budget: Option<&super::capture_allocation::OwnedBudget>) -> Result<Self, CodecError> {
        FixedFields::new(budget).map(Self)
    }
    fn append(&mut self, name: &'names str, reference: RefOwner) -> Result<(), CodecError> {
        self.0.append(name, reference)
    }
}
/// 单次收集最多15个metadata字段，缺失项由get_required按消费顺序拒绝。
/// 只改变查找结果表示；不代替fresh闭包、exact schema或wire后重新读取。
#[doc(hidden)]
pub fn lookup_object_metadata_fixed<'names>(
    source: &mut dyn NodeSource,
    reference: RefView<'_>,
    names: &[&'names str],
) -> Result<FixedFields<'names>, CodecError> {
    if names.len() > 15 {
        return Err(sequence_shape_error("固定字段结果超过15字段"));
    }
    object_fields_output::<MetadataFixedFields<'names>>(
        &mut CodecContext::Source(source),
        reference,
        names,
        false,
    )
    .map(|fields| fields.0)
}

pub(super) trait FieldOutput<'names>: Sized {
    const DEFER_MISSING: bool = false;
    const NATIVE_VECTOR_FIELDS: bool = false;
    type Reference: RefOutput;
    fn new(budget: Option<&super::capture_allocation::OwnedBudget>) -> Result<Self, CodecError>;
    fn append(&mut self, name: &'names str, reference: Self::Reference) -> Result<(), CodecError>;
    fn append_reserved(
        &mut self,
        name: &'names str,
        reference: Self::Reference,
        permit: Option<super::capture_allocation::scratch::NativeReservation>,
        _work: Option<&super::WorkBudget>,
    ) -> Result<(), CodecError> {
        if permit.is_some() {
            return Err(CodecError::scratch(
                super::capture_allocation::scratch::ScratchFailure::Ledger,
            ));
        }
        self.append(name, reference)
    }
}
impl<'names> FieldOutput<'names> for super::capture_allocation::native_owned::NativeRefFields {
    const NATIVE_VECTOR_FIELDS: bool = true;
    type Reference = super::capture_allocation::native_owned::NativeValue<ContentRef>;
    fn new(_budget: Option<&super::capture_allocation::OwnedBudget>) -> Result<Self, CodecError> {
        Ok(Self::default())
    }
    fn append(&mut self, name: &'names str, reference: Self::Reference) -> Result<(), CodecError> {
        self.append_reserved(name, reference, None, None)
    }
    fn append_reserved(
        &mut self,
        name: &'names str,
        reference: Self::Reference,
        permit: Option<super::capture_allocation::scratch::NativeReservation>,
        work: Option<&super::WorkBudget>,
    ) -> Result<(), CodecError> {
        super::capture_allocation::native_owned::NativeRefFields::append_reserved(
            self, name, reference, permit, work,
        )
    }
}
impl<'names> FieldOutput<'names> for CodecFields {
    type Reference = ContentRef;
    fn new(budget: Option<&super::capture_allocation::OwnedBudget>) -> Result<Self, CodecError> {
        Ok(CodecFields::new(budget))
    }
    fn append(&mut self, name: &'names str, reference: ContentRef) -> Result<(), CodecError> {
        CodecFields::append(self, name, reference)
    }
}
impl<'names> FieldOutput<'names> for OwnedRefFields<'names> {
    type Reference = RefOwner;
    fn new(budget: Option<&super::capture_allocation::OwnedBudget>) -> Result<Self, CodecError> {
        budget.map(OwnedRefFields::new).ok_or_else(|| {
            CodecError::static_detail(
                super::capture_allocation::INCOMPLETE,
                "owned fields必须来自实际capture预算",
            )
        })
    }
    fn append(&mut self, name: &'names str, reference: RefOwner) -> Result<(), CodecError> {
        OwnedRefFields::append(self, name, reference)
    }
}
fn object_fields(
    source: &mut CodecContext<'_, '_>,
    reference: &ContentRef,
    names: &[&str],
    exact: bool,
) -> Result<CodecFields, CodecError> {
    object_fields_output(source, reference.into(), names, exact)
}
pub(super) fn object_fields_output<'names, O: FieldOutput<'names>>(
    source: &mut CodecContext<'_, '_>,
    reference: RefView<'_>,
    names: &[&'names str],
    exact: bool,
) -> Result<O, CodecError> {
    let operation_work = source.work_budget();
    let operation_result = source
        .with_read_batch(|source| object_fields_output_inner(source, reference, names, exact));
    if let Some(work) = operation_work {
        work.observe(&operation_result);
    }
    operation_result
}
fn object_fields_output_inner<'names, O: FieldOutput<'names>>(
    source: &mut CodecContext<'_, '_>,
    reference: RefView<'_>,
    names: &[&'names str],
    exact: bool,
) -> Result<O, CodecError> {
    let node = navigate_view(source, reference, &[], false)?;
    if node.tag != tag::OBJECT {
        return Err(step_kind_error("对象字段集", "0x06 对象", node.tag));
    }
    let count = framed_len(&node.body, "对象")?;
    if exact && count != names.len() as u64 {
        return Err(sequence_shape_error("对象字段数与固定 exact 清单不同"));
    }
    let budget = source.work_budget();
    let mut key_buf = [""; 32];
    let keys_heap: WorkVec<&'names str>;
    let keys: &[&'names str] = if budget.is_none() && names.len() <= key_buf.len() {
        let slice = &mut key_buf[..names.len()];
        slice.copy_from_slice(names);
        slice.sort_unstable();
        slice
    } else {
        let mut keys = WorkVec::with_work_capacity(names.len(), budget.as_ref())?;
        keys.extend_from_slice(names)?;
        keys.sort_unstable();
        keys_heap = keys;
        &keys_heap
    };
    if keys.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(CodecError::new(code::DUPLICATE_KEY, "exact 清单重复键"));
    }
    let mut result = O::new(source.budget().as_ref())?;
    let use_inline_stack = budget.is_none();
    let mut inline_stack = [([0u8; 32], 0u64); 64];
    let mut inline_sp = 0usize;
    let mut heap_stack = if use_inline_stack {
        WorkVec::new_work(None)
    } else {
        WorkVec::with_work_capacity(1, budget.as_ref())?
    };
    if use_inline_stack {
        inline_stack[0] = (digest_at(&node.body, 8), count);
        inline_sp = 1;
    } else {
        heap_stack.push((digest_at(&node.body, 8), count))?;
    }
    let mut at = 0;
    let mut previous_key = None;
    // #1394 C §5：仅完整审计 None 的 Subset，在本次 DFS 中保留前/当前两短键。
    // 字节来自本位置实际读取且完整核验；不按摘要复用，也不携带值/闭包证明。
    let short_keys = !exact && source.audit_full_array_scan();
    let mut previous_bytes: Option<ShortKeyBytes<'_>> = None;
    while let Some((digest, count)) = if !heap_stack.is_empty() {
        heap_stack.pop()
    } else if inline_sp > 0 {
        inline_sp -= 1;
        Some(inline_stack[inline_sp])
    } else {
        None
    } {
        match read_seq_node(source, &digest, count)? {
            SeqNode::Empty => {}
            SeqNode::Branch { k, left, right } => {
                // 后续实际读到两子树并逐层检查期望数量；不用为每个字段再下行一遍。
                if use_inline_stack && heap_stack.is_empty() && inline_sp + 2 <= inline_stack.len()
                {
                    inline_stack[inline_sp] = (right, count - k);
                    inline_stack[inline_sp + 1] = (left, k);
                    inline_sp += 2;
                } else {
                    heap_stack.push((right, count - k))?;
                    heap_stack.push((left, k))?;
                }
            }
            SeqNode::Leaf(field) => {
                let (key, value) = read_field(source, &field)?;
                let current_bytes = if short_keys {
                    read_short_key(source, &key)?
                } else {
                    None
                };
                if let Some(previous) = previous_key.filter(|_| !exact) {
                    let order = match (&previous_bytes, &current_bytes) {
                        (Some(a), Some(b)) => a[..].cmp(&b[..]),
                        _ => cmp_key_nodes(source, &previous, &key)?,
                    };
                    match order {
                        Ordering::Less => {}
                        Ordering::Equal => {
                            return Err(CodecError::new(code::DUPLICATE_KEY, "对象重复键"))
                        }
                        Ordering::Greater => {
                            return Err(CodecError::new(
                                code::OBJECT_KEY_ORDER,
                                "对象键未按UTF-8顺序",
                            ))
                        }
                    }
                }
                previous_key = Some(key);
                previous_bytes = current_bytes;
                if !exact {
                    // Metadata输出仅延迟缺失诊断；原Subset仍在相同第一处失败。
                    // 不复制字段/键判据，也不在任何失败后走另一条查找路径。
                    let mut matched = false;
                    while let Some(expected) = keys.get(at) {
                        match cmp_field_key(source, &key, previous_bytes.as_deref(), expected)? {
                            Ordering::Less => break,
                            Ordering::Greater if O::DEFER_MISSING => at += 1,
                            Ordering::Greater => return Err(field_missing_error(expected)),
                            Ordering::Equal => {
                                matched = true;
                                break;
                            }
                        }
                    }
                    if !matched {
                        continue;
                    }
                }
                let expected = keys
                    .get(at)
                    .ok_or_else(|| sequence_shape_error("字段超出清单"))?;
                if cmp_field_key(source, &key, previous_bytes.as_deref(), expected)?
                    != Ordering::Equal
                {
                    return Err(field_missing_error(expected));
                }
                let (kind, extent) = reference_header(source, &value)?;
                let reference = native_reference(source, kind, value, extent)?;
                // std BTree B=6；一个字段保留一个完整节点，上界含至多
                // log2(n)+2 次分裂/新根。键正文另外全额计费。
                let height = usize::BITS as usize - (at + 1).leading_zeros() as usize;
                let node = 11 * std::mem::size_of::<(String, ContentRef)>()
                    + 16 * std::mem::size_of::<usize>();
                let field_bytes = node
                    .checked_mul(height + 2)
                    .and_then(|n| n.checked_add(expected.len()))
                    .ok_or_else(|| {
                        source.work_budget().map_or_else(
                            super::capture_allocation::work::allocation_error,
                            |work| {
                                work.native_failure(
                                    super::capture_allocation::scratch::ScratchFailure::Budget,
                                )
                            },
                        )
                    })?;
                let permit = source.reserve_native(if O::NATIVE_VECTOR_FIELDS {
                    expected.len()
                } else {
                    field_bytes
                })?;
                result.append_reserved(
                    expected,
                    reference,
                    permit,
                    source.work_budget().as_ref(),
                )?;
                at += 1;
            }
        }
    }
    if at != keys.len() && !O::DEFER_MISSING {
        return Err(sequence_shape_error("字段序列长度与清单不符"));
    }
    Ok(result)
}

const INLINE_KEY_MAX: usize = 64;

enum ShortKeyBytes<'capture> {
    Inline { len: u8, buf: [u8; INLINE_KEY_MAX] },
    Owned(Vec<u8>),
    Scoped(VerifierBody<'capture>),
}
impl std::ops::Deref for ShortKeyBytes<'_> {
    type Target = [u8];
    #[inline]
    fn deref(&self) -> &[u8] {
        match self {
            Self::Inline { len, buf } => &buf[..usize::from(*len)],
            Self::Owned(bytes) => bytes.as_slice(),
            Self::Scoped(body) => &body[..],
        }
    }
}

/// 长键不具资格，仍交给既有流式比较；短键必须核唯一空/单叶分解、
/// 实际块角色、精确声明长度和全部 UTF-8。每个逻辑位置重新读当次 F。
fn read_short_key<'capture>(
    source: &mut CodecContext<'_, 'capture>,
    key: &NodeDigest,
) -> Result<Option<ShortKeyBytes<'capture>>, CodecError> {
    let (root, declared) = read_string_header(source, key)?;
    if declared > CHUNK_BYTES as u64 {
        return Ok(None);
    }
    let bytes = match read_seq_node(source, &root, u64::from(declared != 0))? {
        SeqNode::Empty => ShortKeyBytes::Inline {
            len: 0,
            buf: [0u8; INLINE_KEY_MAX],
        },
        SeqNode::Leaf(leaf) => {
            if declared <= INLINE_KEY_MAX as u64
                || (source.work_budget().is_none() && source.budget().is_none())
            {
                source.with_read_slice(&leaf, |t, bytes| {
                    check_chunk(t, bytes)?;
                    if bytes.len() as u64 != declared {
                        return Err(byte_extent_error(bytes.len() as u64, declared));
                    }
                    std::str::from_utf8(bytes).map_err(|_| super::utf8_error())?;
                    if bytes.len() <= INLINE_KEY_MAX {
                        let mut buf = [0u8; INLINE_KEY_MAX];
                        buf[..bytes.len()].copy_from_slice(bytes);
                        Ok(ShortKeyBytes::Inline {
                            len: bytes.len() as u8,
                            buf,
                        })
                    } else {
                        Ok(ShortKeyBytes::Owned(bytes.to_vec()))
                    }
                })?
            } else {
                let (t, bytes) = source.read(&leaf)?;
                check_chunk(t, &bytes)?;
                if bytes.len() as u64 != declared {
                    return Err(byte_extent_error(bytes.len() as u64, declared));
                }
                std::str::from_utf8(&bytes).map_err(|_| super::utf8_error())?;
                ShortKeyBytes::Scoped(bytes)
            }
        }
        SeqNode::Branch { .. } => unreachable!("短键期望块数只能是 0 或 1"),
    };
    Ok(Some(bytes))
}

fn cmp_field_key(
    source: &mut CodecContext<'_, '_>,
    key: &NodeDigest,
    bytes: Option<&[u8]>,
    expected: &str,
) -> Result<Ordering, CodecError> {
    match bytes {
        Some(bytes) => Ok(bytes.cmp(expected.as_bytes())),
        None => cmp_key_bytes(source, key, expected.as_bytes()),
    }
}

/// 片段读取共用的序列头检查；不把未读取的子图当作已完整验证。
pub(super) fn check_range_root_view_ctx(
    source: &mut CodecContext<'_, '_>,
    reference: RefView<'_>,
) -> Result<(), CodecError> {
    let node = navigate_view(source, reference, &[], false)?;
    let count = match reference.kind() {
        Kind::Array | Kind::Object => framed_len(&node.body, "集合")?,
        Kind::String | Kind::Number => {
            framed_len(&node.body, "字节值")?.div_ceil(CHUNK_BYTES as u64)
        }
        Kind::JsonText => {
            // value 的 items 仍是 07；证明须带真实直接 inner header，供后续显式路径选 unit。
            // 只核此头的 F、JsonInner 角色和 extent，不展开其序列或正文。
            let (t, body) = read_value_node(source, &digest_at(&node.body, 0), true)?;
            header_extent(t, &body)?;
            return Ok(());
        }
        _ => return Ok(()),
    };
    let root = digest_at(&node.body, 8);
    if let SeqNode::Branch { k, left, right } = read_seq_node(source, &root, count)? {
        check_branch_children(source, &left, &right, count, k)?;
    }
    Ok(())
}

/// 按原规范序列位置定位对象键；调用方须有界展开键，值仍按完整路径核上下文。
pub(super) fn object_key_at_view_ctx<R: RefOutput>(
    source: &mut CodecContext<'_, '_>,
    reference: RefView<'_>,
    index: u64,
) -> Result<R, CodecError> {
    let node = navigate_view(source, reference, &[], false)?;
    if node.tag != tag::OBJECT {
        return Err(step_kind_error("对象位置", "0x06 对象", node.tag));
    }
    let count = framed_len(&node.body, "对象")?;
    let root = digest_at(&node.body, 8);
    let (_, field) = descend_seq(source, &root, count, index)?;
    let key = read_field(source, &field)?.0;
    for (at, before) in [
        (index.checked_sub(1), true),
        (index.checked_add(1).filter(|i| *i < count), false),
    ] {
        if let Some(at) = at {
            let (_, neighbor) = descend_seq(source, &root, count, at)?;
            let other = read_field(source, &neighbor)?.0;
            let order = if before {
                cmp_key_nodes(source, &other, &key)?
            } else {
                cmp_key_nodes(source, &key, &other)?
            };
            if order != Ordering::Less {
                return Err(CodecError::new(
                    code::OBJECT_KEY_ORDER,
                    "片段对象键非严格UTF-8顺序",
                ));
            }
        }
    }
    let (kind, extent) = reference_header(source, &key)?;
    if kind != Kind::String {
        return Err(step_kind_error("对象键", "0x03 字符串", node.tag));
    }
    native_reference(source, kind, key, extent)
}

/// 只读取覆盖所求区间的规范字节块；不会线性扫描 offset 之前的叶。
pub(super) fn bytes_between_view_ctx(
    source: &mut CodecContext<'_, '_>,
    reference: RefView<'_>,
    offset: u64,
    end: u64,
) -> Result<WorkVec<u8>, CodecError> {
    let node = navigate_view(source, reference, &[], false)?;
    if !matches!(reference.kind(), Kind::String | Kind::Number) {
        return Err(step_kind_error("bytes", "字符串或数字", node.tag));
    }
    let total = framed_len(&node.body, "字节值")?;
    if offset > end || end > total {
        return Err(index_range_error(end, total));
    }
    let count = total.div_ceil(CHUNK_BYTES as u64);
    let root = digest_at(&node.body, 8);
    check_range_root_view_ctx(source, reference)?;
    let mut output = WorkVec::new(source.budget().as_ref());
    if offset == end {
        return Ok(output);
    }
    let has_work = source.work_budget().is_some();
    for index in offset / CHUNK_BYTES as u64..=(end - 1) / CHUNK_BYTES as u64 {
        let (_, leaf) = descend_seq(source, &root, count, index)?;
        let start = index * CHUNK_BYTES as u64;
        let expected = (total - start).min(CHUNK_BYTES as u64);
        let lo = offset.saturating_sub(start) as usize;
        let hi = (end - start).min(expected) as usize;
        if has_work {
            let (tag, body) = source.read(&leaf)?;
            check_chunk(tag, &body)?;
            if body.len() as u64 != expected {
                return Err(byte_extent_error(body.len() as u64, expected));
            }
            source.plain_vec_room(&mut output, hi - lo)?;
            output.extend_from_slice(&body[lo..hi])?;
        } else {
            source.with_read_slice(&leaf, |tag, body| {
                check_chunk(tag, body)?;
                if body.len() as u64 != expected {
                    return Err(byte_extent_error(body.len() as u64, expected));
                }
                output.extend_from_slice(&body[lo..hi])?;
                Ok(())
            })?;
        }
    }
    Ok(output)
}

/// 把路径定位到的真实 0x08 空 body 占位替换为本批 `batch_id` 字符串，只重写该路径的标量
/// 与祖先节点。
///
/// 前置（调用方义务）：`path` 指向的位置确属 §5.4 允许的本批占位之一，且 `batch_id` 已由
/// manifest 配方实际求出。本函数只核形状：目标必须是 0x08 且 body 为空；`batch_id` 必须是
/// `batch3-` + 64 位小写十六进制；替换路径不得进入 json_text 文本视图。
///
/// 返回新根 `ContentRef`。**写成功不是 publish-valid**：请在调用方事务内对结果再跑完整闭包
/// 核验（`verify_template`）与跨根绑定核对。
pub(super) fn replace_batch_placeholder_ctx(
    store: &mut CodecContext<'_, '_>,
    reference: &ContentRef,
    path: &[PathStep],
    batch_id: &str,
) -> Result<ContentRef, CodecError> {
    replace_output(store, reference.into(), path, batch_id)
}
pub(super) fn replace_output<R: RefOutput>(
    store: &mut CodecContext<'_, '_>,
    reference: RefView<'_>,
    path: &[PathStep],
    batch_id: &str,
) -> Result<R, CodecError> {
    let operation_work = store.work_budget();
    let operation_result = replace_output_inner(store, reference, path, batch_id);
    if let Some(work) = operation_work {
        work.observe(&operation_result);
    }
    operation_result
}
fn replace_output_inner<R: RefOutput>(
    store: &mut CodecContext<'_, '_>,
    reference: RefView<'_>,
    path: &[PathStep],
    batch_id: &str,
) -> Result<R, CodecError> {
    check_batch_id(batch_id)?;
    if path.iter().any(|step| matches!(step, PathStep::JsonText)) {
        return Err(CodecError::new(
            path_code::PATH_JSON_TEXT,
            "替换路径不允许进入 json_text 文本视图".to_string(),
        ));
    }

    // 只读通过：定位 + 全部形状核验都在写之前完成。
    let descent = navigate_view(&mut *store, reference, path, true)?;
    if descent.tag != tag::BATCH_SELF {
        return Err(CodecError::new(
            code::VALUE_KIND,
            format!(
                "替换目标必须是 0x08 模板占位，实得 tag=0x{:02x}（{}）",
                descent.tag,
                Kind::from_tag(descent.tag).map_or("内部节点", Kind::name)
            ),
        ));
    }
    if !descent.body.is_empty() {
        return Err(body_shape_error(
            descent.tag,
            &descent.body,
            "占位 body 必须为空",
        ));
    }

    // 写通过：新标量 → 自内向外重建路径祖先（共享子树原样引用）。
    let (mut digest, mut kind, mut extent) = write_batch_string(&mut *store, batch_id)?;
    for ancestor in descent.ancestors.iter().rev() {
        match ancestor {
            Ancestor::Array { declared, branches } => {
                let leaf = store.emit(tag::SEQ_LEAF, &digest)?;
                let fields = rebuild_sequence(store, branches, leaf)?;
                let budget = store.work_budget();
                let mut body = WorkVec::with_work_capacity(40, budget.as_ref())?;
                body.extend_from_slice(&checked_frame_len(*declared)?)?;
                body.extend_from_slice(&fields)?;
                digest = store.emit(tag::ARRAY, &body)?;
                kind = Kind::Array;
                extent = Some(*declared);
            }
            Ancestor::Object {
                declared,
                branches,
                key,
            } => {
                let mut field_body = [0u8; 64];
                field_body[..32].copy_from_slice(key);
                field_body[32..].copy_from_slice(&digest);
                let field = store.emit(tag::OBJECT_FIELD, &field_body)?;
                let leaf = store.emit(tag::SEQ_LEAF, &field)?;
                let fields = rebuild_sequence(store, branches, leaf)?;
                let budget = store.work_budget();
                let mut body = WorkVec::with_work_capacity(40, budget.as_ref())?;
                body.extend_from_slice(&checked_frame_len(*declared)?)?;
                body.extend_from_slice(&fields)?;
                digest = store.emit(tag::OBJECT, &body)?;
                kind = Kind::Object;
                extent = Some(*declared);
            }
        }
    }
    native_reference(store, kind, digest, extent)
}

// ── 定位 ────────────────────────────────────────────────────────────────────

/// 需要按新子摘要重建的一层祖先。
enum Ancestor {
    /// 数组：重建元素序列与 0x05 数组节点。
    Array {
        declared: u64,
        branches: WorkVec<BranchFrame>,
    },
    /// 对象：重建 0x14 字段节点（键不变）、字段序列与 0x06 对象节点。
    Object {
        declared: u64,
        branches: WorkVec<BranchFrame>,
        key: NodeDigest,
    },
}

/// 序列下行时记下的分支帧：从外到内（自根向下）排列，供替换时自内向外重建。
#[derive(Debug, Clone, Copy)]
struct BranchFrame {
    n: u64,
    left: NodeDigest,
    right: NodeDigest,
    went_left: bool,
}

/// 定位结果：目标节点的真实 (tag, body, 摘要) 与祖先重建帧。
const INLINE_VALUE_BODY_MAX: usize = 40;

enum ValueNodeBody<'capture> {
    Inline {
        len: u8,
        buf: [u8; INLINE_VALUE_BODY_MAX],
    },
    Owned(Vec<u8>),
    Scoped(VerifierBody<'capture>),
}
impl std::ops::Deref for ValueNodeBody<'_> {
    type Target = [u8];
    #[inline]
    fn deref(&self) -> &[u8] {
        match self {
            Self::Inline { len, buf } => &buf[..usize::from(*len)],
            Self::Owned(bytes) => bytes.as_slice(),
            Self::Scoped(body) => &body[..],
        }
    }
}

fn read_inline_value_body<'capture>(
    source: &mut CodecContext<'_, 'capture>,
    digest: &NodeDigest,
) -> Result<(u8, ValueNodeBody<'capture>), CodecError> {
    if source.work_budget().is_some() || source.budget().is_some() {
        let (t, body) = source.read(digest)?;
        return Ok((t, ValueNodeBody::Scoped(body)));
    }
    source.with_read_slice(digest, |t, body| {
        if body.len() <= INLINE_VALUE_BODY_MAX {
            let mut buf = [0u8; INLINE_VALUE_BODY_MAX];
            buf[..body.len()].copy_from_slice(body);
            Ok((
                t,
                ValueNodeBody::Inline {
                    len: body.len() as u8,
                    buf,
                },
            ))
        } else {
            Ok((t, ValueNodeBody::Owned(body.to_vec())))
        }
    })
}

struct Descent<'capture> {
    digest: NodeDigest,
    tag: u8,
    body: ValueNodeBody<'capture>,
    ancestors: WorkVec<Ancestor>,
}

/// 沿 path 下行。`forbid_json_text` 为真时（替换）当场拒绝 json_text 步骤。
fn navigate_view<'capture>(
    source: &mut CodecContext<'_, 'capture>,
    reference: RefView<'_>,
    path: &[PathStep],
    forbid_json_text: bool,
) -> Result<Descent<'capture>, CodecError> {
    navigate_path_view(source, reference, &path, forbid_json_text)
}
fn navigate_path_view<'capture>(
    source: &mut CodecContext<'_, 'capture>,
    reference: RefView<'_>,
    path: &dyn PathView,
    forbid_json_text: bool,
) -> Result<Descent<'capture>, CodecError> {
    navigate_path_view_mode(source, reference, path, forbid_json_text, true)
}

fn navigate_path_view_mode<'capture>(
    source: &mut CodecContext<'_, 'capture>,
    reference: RefView<'_>,
    path: &dyn PathView,
    forbid_json_text: bool,
    record_ancestors: bool,
) -> Result<Descent<'capture>, CodecError> {
    let root = reference.digest()?;
    let (mut cur_tag, mut cur_body) = read_inline_value_body(source, &root)?;
    let root_kind = Kind::from_tag(cur_tag).ok_or_else(|| unsupported_value_tag_error(cur_tag))?;
    if root_kind != reference.kind() {
        return Err(CodecError::new(
            code::KIND,
            format!(
                "ContentRef.kind={} 与真实节点 tag={cur_tag:02x}（{}）不符",
                reference.kind().name(),
                root_kind.name()
            ),
        ));
    }
    let root_extent = header_extent(cur_tag, &cur_body)?;
    if root_extent != reference.extent() {
        return Err(CodecError::new(
            code::EXTENT,
            format!(
                "ContentRef.extent={:?} 与真实节点 header {:?} 不符",
                reference.extent(),
                root_extent
            ),
        ));
    }

    let mut cur_digest = root;
    // json_text 上下文：进入文本视图后不再复位（其内部任意深度都受同一禁令）。
    let mut json_inner = false;
    let budget = source.work_budget();
    let keep_ancestors = record_ancestors || budget.is_some();
    let mut ancestors: WorkVec<Ancestor> = if keep_ancestors {
        WorkVec::with_work_capacity(path.len().min(64), budget.as_ref())?
    } else {
        WorkVec::new_work(None)
    };
    for step_position in 0..path.len() {
        match path
            .step(step_position)
            .ok_or_else(|| sequence_shape_error("借用path步骤缺失"))?
        {
            PathStepView::Field(name) => {
                if cur_tag != tag::OBJECT {
                    return Err(step_kind_error("field", "0x06 对象", cur_tag));
                }
                let declared = framed_len(&cur_body, "对象")?;
                let fields_root = digest_at(&cur_body, 8);
                let (t, body, value) = source.with_read_batch(|source| {
                    let (branches, key, value) =
                        find_field_mode(source, &fields_root, declared, name, keep_ancestors)?;
                    if keep_ancestors {
                        ancestors.push(Ancestor::Object {
                            declared,
                            branches,
                            key,
                        })?;
                    }
                    let (t, body) = read_value_node(source, &value, json_inner)?;
                    Ok::<_, CodecError>((t, body, value))
                })?;
                (cur_tag, cur_body, cur_digest) = (t, body, value);
            }
            PathStepView::Index(index) => {
                if cur_tag != tag::ARRAY {
                    return Err(step_kind_error("index", "0x05 数组", cur_tag));
                }
                let declared = framed_len(&cur_body, "数组")?;
                if index >= declared {
                    return Err(index_range_error(index, declared));
                }
                source.before_path_view_index(path, step_position, index)?;
                let elements_root = digest_at(&cur_body, 8);
                let (t, body, leaf) = source.with_read_batch(|source| {
                    let (branches, leaf) =
                        descend_seq_mode(source, &elements_root, declared, index, keep_ancestors)?;
                    if keep_ancestors {
                        ancestors.push(Ancestor::Array { declared, branches })?;
                    }
                    let (t, body) = read_value_node(source, &leaf, json_inner)?;
                    Ok::<_, CodecError>((t, body, leaf))
                })?;
                (cur_tag, cur_body, cur_digest) = (t, body, leaf);
            }
            PathStepView::JsonText => {
                if forbid_json_text {
                    return Err(CodecError::new(
                        path_code::PATH_JSON_TEXT,
                        "替换路径不允许进入 json_text 文本视图".to_string(),
                    ));
                }
                if cur_tag != tag::JSON_TEXT {
                    return Err(step_kind_error("json_text", "0x07 文本视图", cur_tag));
                }
                // 防御式复述：进入后才置 json_inner，故此处通常不可达；语义与 verify 同口径。
                if json_inner {
                    return Err(json_inner_nested_text_error());
                }
                if cur_body.len() != 32 {
                    return Err(body_shape_error(
                        cur_tag,
                        &cur_body,
                        "body 必须是内部值的 32 字节摘要",
                    ));
                }
                let inner = digest_at(&cur_body, 0);
                let (t, body) = read_value_node(source, &inner, true)?;
                json_inner = true;
                (cur_tag, cur_body, cur_digest) = (t, body, inner);
            }
        }
    }
    Ok(Descent {
        digest: cur_digest,
        tag: cur_tag,
        body: cur_body,
        ancestors,
    })
}

/// 读节点并要求它是值节点（0x00..=0x08）。
///
/// `json_inner` 为真表示该位置在某个 json_text 文本视图内部：此处任意深度都不允
/// 0x07（嵌套文本视图）与 0x08（批次占位）——与 `verify` 的 `Flavor::JsonInner` 同口径。
fn read_value_node<'capture>(
    source: &mut CodecContext<'_, 'capture>,
    digest: &NodeDigest,
    json_inner: bool,
) -> Result<(u8, ValueNodeBody<'capture>), CodecError> {
    let (t, body) = read_inline_value_body(source, digest)?;
    if Kind::from_tag(t).is_none() {
        return Err(unsupported_value_tag_error(t));
    }
    if json_inner {
        match t {
            tag::JSON_TEXT => return Err(json_inner_nested_text_error()),
            tag::BATCH_SELF => {
                return Err(CodecError::new(
                    code::JSON_TEXT_INTERNAL_KIND,
                    "json_text 内部不允许批次占位（0x08）".to_string(),
                ))
            }
            _ => {}
        }
    }
    Ok((t, body))
}

fn json_inner_nested_text_error() -> CodecError {
    CodecError::new(
        code::JSON_TEXT_INTERNAL_KIND,
        "json_text 内部不允许再出现文本视图（0x07）".to_string(),
    )
}

fn step_kind_error(step: &str, want: &str, got: u8) -> CodecError {
    CodecError::new(
        path_code::PATH_STEP_KIND,
        format!("{step} 步骤要求 {want} 节点，实得 tag=0x{got:02x}"),
    )
}

fn index_range_error(index: u64, count: u64) -> CodecError {
    CodecError::new(
        path_code::PATH_INDEX_RANGE,
        format!("数组位置 {index} 不小于声明元素数 {count}"),
    )
}

fn field_missing_error(name: &str) -> CodecError {
    CodecError::new(
        path_code::PATH_FIELD_MISSING,
        format!("对象里没有字段 `{name}`"),
    )
}

// ── 规范序列下行（只读面） ──────────────────────────────────────────────────

/// 已按期望叶数核过 header 的序列节点。
#[derive(Debug, Clone, Copy)]
enum SeqNode {
    Empty,
    Leaf(NodeDigest),
    Branch {
        k: u64,
        left: NodeDigest,
        right: NodeDigest,
    },
}

/// 只读结构片段；它不是完整闭包或跨快照资格。形状、摘要及资源门复用路径核。
#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SequenceFragment {
    Empty,
    Leaf(NodeDigest),
    Branch {
        left: super::SequenceRef,
        right: super::SequenceRef,
    },
}

/// 获取真实数组头中的规范序列声明，不枚举成员。
#[doc(hidden)]
pub fn array_sequence_refview(
    source: &mut dyn NodeSource,
    reference: RefView<'_>,
) -> Result<super::SequenceRef, CodecError> {
    let mut source = CodecContext::Source(source);
    let work = source.work_budget();
    let result = (|| {
        let node = navigate_view(&mut source, reference, &[], false)?;
        if node.tag != tag::ARRAY {
            return Err(step_kind_error("数组片段", "0x05 数组", node.tag));
        }
        Ok(super::SequenceRef::from_parts_unchecked(
            digest_at(&node.body, 8),
            framed_len(&node.body, "数组")?,
        ))
    })();
    if let Some(work) = work {
        work.observe(&result);
    }
    result
}

/// 只读一个 M 节点；调用方必须另有同材料完整闭包资格才能跳过未访问子树。
#[doc(hidden)]
pub fn sequence_fragment(
    source: &mut dyn NodeSource,
    reference: super::SequenceRef,
) -> Result<SequenceFragment, CodecError> {
    let mut source = CodecContext::Source(source);
    let work = source.work_budget();
    let result =
        read_seq_node(&mut source, &reference.root(), reference.count()).map(|node| match node {
            SeqNode::Empty => SequenceFragment::Empty,
            SeqNode::Leaf(value) => SequenceFragment::Leaf(value),
            SeqNode::Branch { k, left, right } => SequenceFragment::Branch {
                left: super::SequenceRef::from_parts_unchecked(left, k),
                right: super::SequenceRef::from_parts_unchecked(right, reference.count() - k),
            },
        });
    if let Some(work) = work {
        work.observe(&result);
    }
    result
}

/// 单节点核验：摘要↔(tag, body) 重算、tag/长度与期望叶数、分支声明 n 等于期望叶数。
/// 只核这一个节点（同 `sequence.rs` 的触碰边界口径；更深子树不在本层核）。
fn read_seq_node(
    source: &mut CodecContext<'_, '_>,
    digest: &NodeDigest,
    count: u64,
) -> Result<SeqNode, CodecError> {
    if count > MAX_FRAME_LEN {
        return Err(length_overflow_error(format!(
            "序列期望叶数 {count} 超过 2^63-1"
        )));
    }
    if count == 0 {
        // 空节点由规范唯一确定，但**不能拿摘要代原件**：已触碰的位置仍须读出实际节点，
        // 逐项核 (tag, body) 与摘要——缺原件一律拒绝（同 read_checked 口径）。
        let empty = frame(tag::SEQ_EMPTY, &[]);
        return source.with_read_slice(digest, |t, body| {
            if t != tag::SEQ_EMPTY || *digest != empty {
                return Err(sequence_shape_error(format!(
                    "叶数为 0 的序列根必须是空序列节点 {}，实得 tag=0x{t:02x}（{}）",
                    root_string(&empty),
                    root_string(digest)
                )));
            }
            if !body.is_empty() {
                return Err(body_shape_error(t, body, "空序列 body 必须为空"));
            }
            Ok(SeqNode::Empty)
        });
    }
    source.with_read_slice(digest, |t, body| {
        if count == 1 {
            if t != tag::SEQ_LEAF {
                return Err(sequence_shape_error(format!(
                    "叶数为 1 的序列根必须是单叶序列节点 0x12，实得 tag=0x{t:02x}（{}）",
                    root_string(digest)
                )));
            }
            if body.len() != 32 {
                return Err(sequence_shape_error(format!(
                    "单叶序列 body 必须是 32 字节叶摘要，实得 {} 字节（{}）",
                    body.len(),
                    root_string(digest)
                )));
            }
            return Ok(SeqNode::Leaf(digest_at(body, 0)));
        }
        if t != tag::SEQ_BRANCH {
            return Err(sequence_shape_error(format!(
                "叶数 {count} ≥ 2 的序列根必须是分支序列节点 0x13，实得 tag=0x{t:02x}（{}）",
                root_string(digest)
            )));
        }
        if body.len() != 72 {
            return Err(sequence_shape_error(format!(
                "分支序列 body 必须是 U64(n) + 左右子摘要（72 字节），实得 {} 字节（{}）",
                body.len(),
                root_string(digest)
            )));
        }
        let declared = be_u64(body);
        if declared > MAX_FRAME_LEN {
            return Err(length_overflow_error(format!(
                "分支序列声明 n={declared} 超过 2^63-1（{}）",
                root_string(digest)
            )));
        }
        if declared != count {
            return Err(sequence_shape_error(format!(
                "分支序列声明 n={declared} 与期望叶数 {count} 不符（{}）",
                root_string(digest)
            )));
        }
        let k = split_index(count).expect("count ≥ 2 时 k 必然存在");
        Ok(SeqNode::Branch {
            k,
            left: digest_at(body, 8),
            right: digest_at(body, 40),
        })
    })
}

/// 核分支两侧的直接子节点各自应有的叶数（k 规则在本地边界的实例）。
fn check_branch_children(
    source: &mut CodecContext<'_, '_>,
    left: &NodeDigest,
    right: &NodeDigest,
    n: u64,
    k: u64,
) -> Result<(), CodecError> {
    read_seq_node(source, left, k)?;
    read_seq_node(source, right, n - k)?;
    Ok(())
}

/// 按 §5.2 的 k 规则下行到叶位置 `index`（只走一条路径，不展开叶）。
fn descend_seq(
    source: &mut CodecContext<'_, '_>,
    root: &NodeDigest,
    count: u64,
    index: u64,
) -> Result<(WorkVec<BranchFrame>, NodeDigest), CodecError> {
    descend_seq_mode(source, root, count, index, true)
}

fn descend_seq_mode(
    source: &mut CodecContext<'_, '_>,
    root: &NodeDigest,
    count: u64,
    index: u64,
    record_branches: bool,
) -> Result<(WorkVec<BranchFrame>, NodeDigest), CodecError> {
    if index >= count {
        return Err(index_range_error(index, count));
    }
    let budget = source.work_budget();
    let mut branches: WorkVec<BranchFrame> = WorkVec::new_work(budget.as_ref());
    let mut node = read_seq_node(source, root, count)?;
    let mut at = index;
    let mut n = count;
    loop {
        match node {
            SeqNode::Empty => return Err(index_range_error(index, count)),
            SeqNode::Leaf(leaf) => {
                // 叶本身若是序列节点，规范分解就已被破坏（与 verify 同口径）。
                source.with_read_slice(&leaf, |t, _body| {
                    if is_sequence_tag(t) {
                        return Err(sequence_shape_error(format!(
                            "元素序列的叶不能又是序列节点（tag={t:02x}）"
                        )));
                    }
                    Ok(())
                })?;
                return Ok((branches, leaf));
            }
            SeqNode::Branch { k, left, right } => {
                // #1757：两侧仍依原顺序实际读取并核验；所选节点直接交给下一轮。
                let left_node = read_seq_node(source, &left, k)?;
                let right_node = read_seq_node(source, &right, n - k)?;
                if at < k {
                    if record_branches {
                        branches.push(BranchFrame {
                            n,
                            left,
                            right,
                            went_left: true,
                        })?;
                    }
                    node = if source.preserve_sequence_read_trace() {
                        read_seq_node(source, &left, k)?
                    } else {
                        left_node
                    };
                    n = k;
                } else {
                    if record_branches {
                        branches.push(BranchFrame {
                            n,
                            left,
                            right,
                            went_left: false,
                        })?;
                    }
                    node = if source.preserve_sequence_read_trace() {
                        read_seq_node(source, &right, n - k)?
                    } else {
                        right_node
                    };
                    at -= k;
                    n -= k;
                }
            }
        }
    }
}

/// 沿 k 规则下行到最左（`right=false`）／最右（`right=true`）叶。
fn boundary_leaf(
    source: &mut CodecContext<'_, '_>,
    root: &NodeDigest,
    count: u64,
    right: bool,
) -> Result<NodeDigest, CodecError> {
    let node = read_seq_node(source, root, count)?;
    boundary_leaf_from_node(source, node, count, right)
}

fn boundary_leaf_from_node(
    source: &mut CodecContext<'_, '_>,
    mut node: SeqNode,
    mut n: u64,
    right: bool,
) -> Result<NodeDigest, CodecError> {
    loop {
        match node {
            SeqNode::Empty => {
                return Err(sequence_shape_error(
                    "边界下行遇到空序列（期望叶数 ≥ 1）".to_string(),
                ))
            }
            SeqNode::Leaf(leaf) => return Ok(leaf),
            SeqNode::Branch {
                k,
                left,
                right: right_digest,
            } => {
                let left_node = read_seq_node(source, &left, k)?;
                let right_node = read_seq_node(source, &right_digest, n - k)?;
                if right {
                    node = if source.preserve_sequence_read_trace() {
                        read_seq_node(source, &right_digest, n - k)?
                    } else {
                        right_node
                    };
                    n -= k;
                } else {
                    node = if source.preserve_sequence_read_trace() {
                        read_seq_node(source, &left, k)?
                    } else {
                        left_node
                    };
                    n = k;
                }
            }
        }
    }
}

/// 读 0x14 字段节点，返回 (键摘要, 值摘要)。
fn read_field(
    source: &mut CodecContext<'_, '_>,
    digest: &NodeDigest,
) -> Result<(NodeDigest, NodeDigest), CodecError> {
    source.with_read_slice(digest, |t, body| {
        if t != tag::OBJECT_FIELD || body.len() != 64 {
            return Err(sequence_shape_error(format!(
                "对象字段序列的叶必须是 0x14 字段节点（64 字节 body），读到 tag={t:02x}（{} 字节）",
                body.len()
            )));
        }
        Ok((digest_at(body, 0), digest_at(body, 32)))
    })
}

/// 按 UTF-8 键序在下行路径上查找字段；只读字段节点与键字节块，不展开字段值。
///
/// 每层用左子树末键与右子树首键核一遍规范键序（左 < 右），再以左子树末键决定去向：
/// `wanted <= 左末键` 走左，否则走右。查找不到即 `path_field_missing`。
fn find_field_mode(
    source: &mut CodecContext<'_, '_>,
    root: &NodeDigest,
    count: u64,
    name: &str,
    record_branches: bool,
) -> Result<(WorkVec<BranchFrame>, NodeDigest, NodeDigest), CodecError> {
    find_field_optional_mode(source, root, count, name, record_branches)?
        .ok_or_else(|| field_missing_error(name))
}

fn read_single_chunk_key_bytes<'capture>(
    source: &mut CodecContext<'_, 'capture>,
    bytes_root: &NodeDigest,
    declared: u64,
) -> Result<Option<ShortKeyBytes<'capture>>, CodecError> {
    if declared > CHUNK_BYTES as u64 {
        return Ok(None);
    }
    enum RootSeq {
        Empty,
        Leaf(NodeDigest),
        Other,
    }
    let seq = source.with_read_slice(bytes_root, |st, sbody| {
        if declared == 0 {
            if st == tag::SEQ_EMPTY && sbody.is_empty() {
                return Ok(RootSeq::Empty);
            }
            return Ok(RootSeq::Other);
        }
        if st != tag::SEQ_LEAF || sbody.len() != 32 {
            return Ok(RootSeq::Other);
        }
        Ok(RootSeq::Leaf(digest_at(sbody, 0)))
    })?;
    let leaf = match seq {
        RootSeq::Empty => {
            return Ok(Some(ShortKeyBytes::Inline {
                len: 0,
                buf: [0u8; INLINE_KEY_MAX],
            }));
        }
        RootSeq::Other => return Ok(None),
        RootSeq::Leaf(leaf) => leaf,
    };
    if source.work_budget().is_none() && source.budget().is_none() {
        let out = source.with_read_slice(&leaf, |lt, chunk| {
            check_chunk(lt, chunk)?;
            if chunk.len() <= INLINE_KEY_MAX {
                let mut buf = [0u8; INLINE_KEY_MAX];
                buf[..chunk.len()].copy_from_slice(chunk);
                Ok(ShortKeyBytes::Inline {
                    len: chunk.len() as u8,
                    buf,
                })
            } else {
                Ok(ShortKeyBytes::Owned(chunk.to_vec()))
            }
        })?;
        return Ok(Some(out));
    }
    let (lt, chunk) = source.read(&leaf)?;
    check_chunk(lt, &chunk)?;
    Ok(Some(ShortKeyBytes::Scoped(chunk)))
}

fn cmp_single_chunk_vs_wanted(
    chunk: &[u8],
    declared: u64,
    wanted: &[u8],
) -> Result<Ordering, CodecError> {
    let common = chunk.len().min(wanted.len());
    match chunk[..common].cmp(&wanted[..common]) {
        Ordering::Equal => {}
        other => return Ok(other),
    }
    if chunk.len() > wanted.len() {
        return Ok(Ordering::Greater);
    }
    if chunk.len() as u64 != declared {
        return Err(byte_extent_error(chunk.len() as u64, declared));
    }
    Ok(if chunk.len() == wanted.len() {
        Ordering::Equal
    } else {
        Ordering::Less
    })
}

fn cmp_branch_keys_and_wanted(
    source: &mut CodecContext<'_, '_>,
    left_key: &NodeDigest,
    right_key: &NodeDigest,
    wanted: &[u8],
    need_right_vs_wanted: bool,
) -> Result<(Ordering, Option<Ordering>), CodecError> {
    if left_key == right_key {
        return Err(CodecError::new(
            code::DUPLICATE_KEY,
            "对象出现重复键（同一键摘要跨分支重复）".to_string(),
        ));
    }
    let (root_a, declared_a) = read_string_header(source, left_key)?;
    let (root_b, declared_b) = read_string_header(source, right_key)?;
    if declared_a <= CHUNK_BYTES as u64 && declared_b <= CHUNK_BYTES as u64 {
        if let Some(a_bytes) = read_single_chunk_key_bytes(source, &root_a, declared_a)? {
            if let Some(b_bytes) = read_single_chunk_key_bytes(source, &root_b, declared_b)? {
                match a_bytes[..].cmp(&b_bytes[..]) {
                    Ordering::Less => {}
                    Ordering::Greater => {
                        return Err(CodecError::new(
                            code::OBJECT_KEY_ORDER,
                            "对象键未按 UTF-8 字节升序".to_string(),
                        ))
                    }
                    Ordering::Equal => {
                        if a_bytes.len() as u64 != declared_a {
                            return Err(byte_extent_error(a_bytes.len() as u64, declared_a));
                        }
                        if b_bytes.len() as u64 != declared_b {
                            return Err(byte_extent_error(b_bytes.len() as u64, declared_b));
                        }
                        return Err(CodecError::new(
                            code::DUPLICATE_KEY,
                            "对象出现重复键（同一键摘要跨分支重复）".to_string(),
                        ));
                    }
                }
                let left_vs_wanted = cmp_single_chunk_vs_wanted(&a_bytes, declared_a, wanted)?;
                let right_vs_wanted = if need_right_vs_wanted && left_vs_wanted == Ordering::Less {
                    Some(cmp_single_chunk_vs_wanted(&b_bytes, declared_b, wanted)?)
                } else {
                    None
                };
                return Ok((left_vs_wanted, right_vs_wanted));
            }
        }
    }
    match cmp_key_nodes(source, left_key, right_key)? {
        Ordering::Less => {}
        Ordering::Equal => {
            return Err(CodecError::new(
                code::DUPLICATE_KEY,
                "对象出现重复键（同一键摘要跨分支重复）".to_string(),
            ))
        }
        Ordering::Greater => {
            return Err(CodecError::new(
                code::OBJECT_KEY_ORDER,
                "对象键未按 UTF-8 字节升序".to_string(),
            ))
        }
    }
    Ok((cmp_key_bytes(source, left_key, wanted)?, None))
}

fn find_field_optional_mode(
    source: &mut CodecContext<'_, '_>,
    root: &NodeDigest,
    count: u64,
    name: &str,
    record_branches: bool,
) -> Result<Option<(WorkVec<BranchFrame>, NodeDigest, NodeDigest)>, CodecError> {
    let wanted = name.as_bytes();
    let budget = source.work_budget();
    let keep_branches = record_branches || budget.is_some();
    let mut branches: WorkVec<BranchFrame> = WorkVec::new_work(budget.as_ref());
    let mut n = count;
    if n == 0 {
        return Ok(None);
    }
    let preserve = source.preserve_sequence_read_trace();
    let mut node = read_seq_node(source, root, n)?;
    loop {
        match node {
            SeqNode::Empty => return Ok(None),
            SeqNode::Leaf(field) => {
                let (key, value) = read_field(source, &field)?;
                return match cmp_key_bytes(source, &key, wanted)? {
                    Ordering::Equal => Ok(Some((branches, key, value))),
                    _ => Ok(None),
                };
            }
            SeqNode::Branch { k, left, right } => {
                let left_node = read_seq_node(source, &left, k)?;
                let right_node = read_seq_node(source, &right, n - k)?;
                let left_max = if preserve {
                    boundary_leaf(source, &left, k, true)?
                } else {
                    boundary_leaf_from_node(source, left_node, k, true)?
                };
                let right_min = if preserve {
                    boundary_leaf(source, &right, n - k, false)?
                } else {
                    boundary_leaf_from_node(source, right_node, n - k, false)?
                };
                let (left_key, left_val) = read_field(source, &left_max)?;
                let (right_key, right_val) = read_field(source, &right_min)?;
                let (left_vs_wanted, right_vs_wanted) = if preserve {
                    match cmp_key_nodes(source, &left_key, &right_key)? {
                        Ordering::Less => {}
                        Ordering::Equal => {
                            return Err(CodecError::new(
                                code::DUPLICATE_KEY,
                                "对象出现重复键（同一键摘要跨分支重复）".to_string(),
                            ))
                        }
                        Ordering::Greater => {
                            return Err(CodecError::new(
                                code::OBJECT_KEY_ORDER,
                                "对象键未按 UTF-8 字节升序".to_string(),
                            ))
                        }
                    }
                    (cmp_key_bytes(source, &left_key, wanted)?, None)
                } else {
                    cmp_branch_keys_and_wanted(
                        source,
                        &left_key,
                        &right_key,
                        wanted,
                        matches!(right_node, SeqNode::Leaf(_)),
                    )?
                };
                if left_vs_wanted == Ordering::Less {
                    if keep_branches {
                        branches.push(BranchFrame {
                            n,
                            left,
                            right,
                            went_left: false,
                        })?;
                    }
                    if !preserve && matches!(right_node, SeqNode::Leaf(_)) {
                        if let Some(rv) = right_vs_wanted {
                            return Ok(match rv {
                                Ordering::Equal => Some((branches, right_key, right_val)),
                                _ => None,
                            });
                        }
                    }
                    n -= k;
                    node = if preserve {
                        read_seq_node(source, &right, n)?
                    } else {
                        right_node
                    };
                } else {
                    if keep_branches {
                        branches.push(BranchFrame {
                            n,
                            left,
                            right,
                            went_left: true,
                        })?;
                    }
                    if !preserve && matches!(left_node, SeqNode::Leaf(_)) {
                        return Ok(match left_vs_wanted {
                            Ordering::Equal => Some((branches, left_key, left_val)),
                            _ => None,
                        });
                    }
                    n = k;
                    node = if preserve {
                        read_seq_node(source, &left, n)?
                    } else {
                        left_node
                    };
                }
            }
        }
    }
}

/// 读字符串节点 header，返回 (字节序列根, 声明字节数)。
fn read_string_header(
    source: &mut CodecContext<'_, '_>,
    digest: &NodeDigest,
) -> Result<(NodeDigest, u64), CodecError> {
    source.with_read_slice(digest, |t, body| {
        if t != tag::STRING {
            return Err(CodecError::new(
                code::VALUE_KIND,
                format!("对象键必须是字符串节点（0x03），读到 tag={t:02x}"),
            ));
        }
        let declared = framed_len(body, "字符串")?;
        Ok((digest_at(body, 8), declared))
    })
}

/// 键与目标字段名的字节序比较：首个差异即定序，不收集整串。
/// 读到全部字节且长度一致才算相等；键更长为 Greater、更短为 Less。
fn cmp_key_bytes(
    source: &mut CodecContext<'_, '_>,
    key: &NodeDigest,
    wanted: &[u8],
) -> Result<Ordering, CodecError> {
    let (bytes_root, declared) = read_string_header(source, key)?;
    if declared <= CHUNK_BYTES as u64
        && source.work_budget().is_none()
        && !source.preserve_sequence_read_trace()
    {
        enum FastKeySeq {
            Empty,
            Leaf(NodeDigest),
            Other,
        }
        let seq = source.with_read_slice(&bytes_root, |st, sbody| {
            if st == tag::SEQ_EMPTY {
                if !sbody.is_empty() {
                    return Err(body_shape_error(st, sbody, "空序列 body 必须为空"));
                }
                if declared != 0 {
                    return Err(byte_extent_error(0, declared));
                }
                return Ok(FastKeySeq::Empty);
            }
            if st == tag::SEQ_LEAF && sbody.len() == 32 {
                return Ok(FastKeySeq::Leaf(digest_at(sbody, 0)));
            }
            Ok(FastKeySeq::Other)
        })?;
        match seq {
            FastKeySeq::Empty => {
                return Ok(if wanted.is_empty() {
                    Ordering::Equal
                } else {
                    Ordering::Less
                });
            }
            FastKeySeq::Leaf(leaf) => {
                return source.with_read_slice(&leaf, |lt, chunk| {
                    check_chunk(lt, chunk)?;
                    cmp_single_chunk_vs_wanted(chunk, declared, wanted)
                });
            }
            FastKeySeq::Other => {}
        }
    }
    let mut iter = LeafIter::new(bytes_root, source.work_budget().as_ref())?;
    let mut pos = 0usize;
    let mut total: u64 = 0;
    while let Some((lt, _leaf, chunk)) = iter.next_context(source)? {
        check_chunk(lt, &chunk)?;
        total += chunk.len() as u64;
        let rem = &wanted[pos..];
        let common = chunk.len().min(rem.len());
        match chunk[..common].cmp(&rem[..common]) {
            Ordering::Equal => {}
            other => return Ok(other),
        }
        if chunk.len() > rem.len() {
            return Ok(Ordering::Greater);
        }
        pos += common;
    }
    if total != declared {
        return Err(byte_extent_error(total, declared));
    }
    Ok(if pos == wanted.len() {
        Ordering::Equal
    } else {
        Ordering::Less
    })
}

/// 两个键摘要的字节序比较（规范键序判定用）：同摘要即同键，不读内容。
fn cmp_key_nodes(
    source: &mut CodecContext<'_, '_>,
    a: &NodeDigest,
    b: &NodeDigest,
) -> Result<Ordering, CodecError> {
    if a == b {
        return Ok(Ordering::Equal);
    }
    let (root_a, declared_a) = read_string_header(source, a)?;
    let (root_b, declared_b) = read_string_header(source, b)?;
    let mut iter_a = LeafIter::new(root_a, source.work_budget().as_ref())?;
    let mut iter_b = LeafIter::new(root_b, source.work_budget().as_ref())?;
    let mut buf_a = VerifierBody::empty();
    let mut buf_b = VerifierBody::empty();
    let mut pos_a = 0usize;
    let mut pos_b = 0usize;
    let mut total_a: u64 = 0;
    let mut total_b: u64 = 0;
    loop {
        if pos_a == buf_a.len() {
            match iter_a.next_context(source)? {
                Some((lt, _leaf, chunk)) => {
                    check_chunk(lt, &chunk)?;
                    total_a += chunk.len() as u64;
                    buf_a = chunk;
                    pos_a = 0;
                }
                None => buf_a.clear(),
            }
        }
        if pos_b == buf_b.len() {
            match iter_b.next_context(source)? {
                Some((lt, _leaf, chunk)) => {
                    check_chunk(lt, &chunk)?;
                    total_b += chunk.len() as u64;
                    buf_b = chunk;
                    pos_b = 0;
                }
                None => buf_b.clear(),
            }
        }
        match (pos_a < buf_a.len(), pos_b < buf_b.len()) {
            (false, false) => break,
            (false, true) => return Ok(Ordering::Less),
            (true, false) => return Ok(Ordering::Greater),
            (true, true) => {}
        }
        let x = buf_a[pos_a];
        let y = buf_b[pos_b];
        if x != y {
            return Ok(if x < y {
                Ordering::Less
            } else {
                Ordering::Greater
            });
        }
        pos_a += 1;
        pos_b += 1;
    }
    if total_a != declared_a {
        return Err(byte_extent_error(total_a, declared_a));
    }
    if total_b != declared_b {
        return Err(byte_extent_error(total_b, declared_b));
    }
    Ok(Ordering::Equal)
}

fn check_chunk(lt: u8, chunk: &[u8]) -> Result<(), CodecError> {
    if lt != tag::BYTES_CHUNK {
        return Err(byte_chunk_shape_error(format!(
            "字节序列的叶必须是 0x10 块节点，读到 tag={lt:02x}"
        )));
    }
    if chunk.is_empty() || chunk.len() > CHUNK_BYTES {
        return Err(byte_chunk_shape_error(format!(
            "块长度 {} 必须落在 1..=4096",
            chunk.len()
        )));
    }
    Ok(())
}

// ── 写入（只由替换调用） ────────────────────────────────────────────────────

/// 本批 batch_id 形状：`batch3-` + 64 位小写十六进制（§5.3 的 `batch3-` 前缀）。
fn check_batch_id(batch_id: &str) -> Result<(), CodecError> {
    let bad = |why: &str| {
        CodecError::new(
            path_code::BATCH_ID,
            format!("batch_id `{batch_id}` 非法：{why}"),
        )
    };
    let hex = batch_id
        .strip_prefix("batch3-")
        .ok_or_else(|| bad("缺少 `batch3-` 前缀"))?;
    if hex.len() != 64 {
        return Err(bad("十六进制长度必须是 64"));
    }
    if !hex
        .bytes()
        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return Err(bad("只允许 0-9 与小写 a-f"));
    }
    Ok(())
}

/// 写 batch_id 字符串值：复用编码面的字符串节点写法（0x03 = U64 长度 + 字节序列根）。
fn write_batch_string(
    store: &mut CodecContext<'_, '_>,
    text: &str,
) -> Result<(NodeDigest, Kind, Option<u64>), CodecError> {
    let n = u64::try_from(text.len())
        .map_err(|_| length_overflow_error("字符串字节数超过 u64 表达".to_string()))?;
    let digest = write_string_node(&mut *store, text)?;
    Ok((digest, Kind::String, Some(n)))
}

/// 自内向外重建分支链：每层写入同一 n 的新 0x13 节点，另一侧子树原样引用。
fn rebuild_sequence(
    store: &mut CodecContext<'_, '_>,
    branches: &[BranchFrame],
    mut child: NodeDigest,
) -> Result<NodeDigest, CodecError> {
    for f in branches.iter().rev() {
        let mut body = [0u8; 72];
        body[..8].copy_from_slice(&checked_frame_len(f.n)?);
        if f.went_left {
            body[8..40].copy_from_slice(&child);
            body[40..72].copy_from_slice(&f.right);
        } else {
            body[8..40].copy_from_slice(&f.left);
            body[40..72].copy_from_slice(&child);
        }
        let digest = store.emit(tag::SEQ_BRANCH, &body)?;
        child = digest;
    }
    Ok(child)
}

pub fn lookup_path(
    s: &mut dyn NodeSource,
    r: &ContentRef,
    p: &[PathStep],
) -> Result<ContentRef, CodecError> {
    lookup_path_ctx(&mut CodecContext::Source(s), r, p)
}
pub fn lookup_array_items(
    s: &mut dyn NodeSource,
    r: &ContentRef,
) -> Result<Vec<ContentRef>, CodecError> {
    lookup_array_items_ctx(&mut CodecContext::Source(s), r)?.into_plain()
}
pub fn lookup_object_fields(
    s: &mut dyn NodeSource,
    r: &ContentRef,
    n: &[&str],
) -> Result<std::collections::BTreeMap<String, ContentRef>, CodecError> {
    lookup_object_fields_ctx(&mut CodecContext::Source(s), r, n)?.into_plain()
}
pub fn lookup_object_fields_subset(
    s: &mut dyn NodeSource,
    r: &ContentRef,
    n: &[&str],
) -> Result<std::collections::BTreeMap<String, ContentRef>, CodecError> {
    lookup_object_fields_subset_ctx(&mut CodecContext::Source(s), r, n)?.into_plain()
}
pub fn replace_batch_placeholder(
    s: &mut dyn NodeStore,
    r: &ContentRef,
    p: &[PathStep],
    b: &str,
) -> Result<ContentRef, CodecError> {
    replace_batch_placeholder_ctx(&mut CodecContext::Store(s), r, p, b)
}

/// Root node role/header kernel, also used by content_ref_ctx through the worker's adapter.
pub(super) fn reference_header(
    source: &mut CodecContext<'_, '_>,
    digest: &NodeDigest,
) -> Result<(Kind, Option<u64>), CodecError> {
    source.with_read_slice(digest, |t, body| {
        let kind = Kind::from_tag(t).ok_or_else(|| unsupported_value_tag_error(t))?;
        let extent = header_extent(t, body)?;
        Ok((kind, extent))
    })
}

#[cfg(all(test, not(feature = "s_economic_slim_lib_testonly")))]
mod owned_error_order_tests {
    use super::super::{write_value, MemoryNodes, NodeRead, Value};
    use super::*;
    #[test]
    fn common_owned_result_kernel_keeps_sourceerr_and_index_gate_precedence() {
        struct Failure {
            nodes: MemoryNodes,
            reads: usize,
            gates: usize,
            stop: usize,
            gate_error: bool,
        }
        impl NodeSource for Failure {
            fn read(&mut self, d: &NodeDigest) -> Result<NodeRead, CodecError> {
                self.reads += 1;
                if self.reads == self.stop {
                    return Err(CodecError::static_detail(
                        code::SOURCE,
                        "exact source failure",
                    ));
                }
                self.nodes.read(d)
            }
            fn before_path_index(&mut self, _: &[PathStep], _: u64) -> Result<(), CodecError> {
                self.gates += 1;
                if self.gate_error {
                    Err(CodecError::static_detail(
                        code::SOURCE,
                        "exact deadline/index gate",
                    ))
                } else {
                    Ok(())
                }
            }
        }
        let mut nodes = MemoryNodes::new();
        let reference = write_value(&mut nodes, &Value::Array(vec![Value::Null]))
            .unwrap()
            .content_ref();
        for (stop, gate_error) in [(1, false), (2, false), (usize::MAX, true)] {
            let mut normal = Failure {
                nodes: nodes.clone(),
                reads: 0,
                gates: 0,
                stop,
                gate_error,
            };
            let mut owned = Failure {
                nodes: nodes.clone(),
                reads: 0,
                gates: 0,
                stop,
                gate_error,
            };
            let steps = [PathStep::Index(0)];
            let expected =
                lookup_path_ctx(&mut CodecContext::Source(&mut normal), &reference, &steps)
                    .unwrap_err();
            // Test-only use of the shared representation kernel, not a public owned facade.
            let actual = lookup_path_output::<RefOwner>(
                &mut CodecContext::Source(&mut owned),
                (&reference).into(),
                &steps,
            )
            .unwrap_err();
            assert_eq!(actual, expected);
            assert_eq!(owned.reads, normal.reads);
            assert_eq!(owned.gates, normal.gates);
        }
    }
}

/// normal动态来源的借用Ref适配；不选择Owned容器或另一份预算。
#[doc(hidden)]
pub fn lookup_path_refview(
    source: &mut dyn NodeSource,
    reference: RefView<'_>,
    path: &[PathStep],
) -> Result<ContentRef, CodecError> {
    lookup_path_output(&mut CodecContext::Source(source), reference, path)
}
#[doc(hidden)]
pub fn lookup_path_view_refview(
    source: &mut dyn NodeSource,
    reference: RefView<'_>,
    path: &dyn PathView,
) -> Result<ContentRef, CodecError> {
    lookup_path_view_output(&mut CodecContext::Source(source), reference, path, false)
}
#[doc(hidden)]
pub fn lookup_fields_refview(
    source: &mut dyn NodeSource,
    reference: RefView<'_>,
    names: &[&str],
    subset: bool,
) -> Result<CodecFields, CodecError> {
    object_fields_output(&mut CodecContext::Source(source), reference, names, !subset)
}

/// normal动态存储的借用Ref写入适配；Owned写面仍要求实际Closed owner。
#[doc(hidden)]
pub fn replace_batch_placeholder_refview(
    store: &mut dyn NodeStore,
    reference: RefView<'_>,
    path: &[PathStep],
    batch: &str,
) -> Result<ContentRef, CodecError> {
    replace_output(&mut CodecContext::Store(store), reference, path, batch)
}
pub(super) fn replace_batch_placeholder_owned_ctx(
    store: &mut super::ClosedCapturedOwner<'_>,
    reference: RefView<'_>,
    path: &[PathStep],
    batch: &str,
) -> Result<RefOwner, CodecError> {
    replace_output(&mut CodecContext::Closed(store), reference, path, batch)
}

/// normal动态来源的借用数组枚举；同核返回普通ContentRef，不选择Owned或另一份预算。
#[doc(hidden)]
pub fn lookup_array_items_refview(
    source: &mut dyn NodeSource,
    reference: RefView<'_>,
) -> Result<Vec<ContentRef>, CodecError> {
    lookup_array_output(&mut CodecContext::Source(source), reference)?.into_plain()
}

#[cfg(all(test, not(feature = "s_economic_slim_lib_testonly")))]
mod fixed_fields_tests {
    use super::*;
    use crate::s_content::{write_value, MemoryNodes, Value};

    #[test]
    fn fixed_fields_exact_matches_existing_refs_and_rejects_before_read_above_bound() {
        struct Reads {
            nodes: MemoryNodes,
            reads: usize,
        }
        impl NodeSource for Reads {
            fn read(&mut self, d: &NodeDigest) -> Result<super::super::NodeRead, CodecError> {
                self.reads += 1;
                self.nodes.read(d)
            }
        }
        let mut source = Reads {
            nodes: MemoryNodes::new(),
            reads: 0,
        };
        let root = write_value(
            &mut source.nodes,
            &Value::Object(vec![
                (
                    "a".into(),
                    Value::Number(super::super::NumberToken::parse("7").unwrap()),
                ),
                ("b".into(), Value::Null),
            ]),
        )
        .unwrap()
        .content_ref();
        let old = lookup_object_fields(&mut source, &root, &["b", "a"]).unwrap();
        let new = lookup_object_fields_fixed(&mut source, (&root).into(), &["b", "a"]).unwrap();
        assert_eq!(new.len(), 2);
        for key in ["a", "b"] {
            let current = new.get(key).unwrap();
            assert_eq!(current.digest(), old[key].digest().unwrap());
            assert_eq!(current.kind(), old[key].kind);
            assert_eq!(current.extent(), old[key].extent);
            assert_eq!(current.format(), old[key].format);
            assert_eq!(current.root(), old[key].root);
        }
        let reads = source.reads;
        assert!(lookup_object_fields_fixed(&mut source, (&root).into(), &["a"; 16]).is_err());
        assert_eq!(source.reads, reads, "上界先于来源读取");
        for names in [&["a"][..], &["a", "b", "c"][..], &["a", "a"][..]] {
            let old = lookup_object_fields(&mut source, &root, names)
                .err()
                .unwrap();
            let new = lookup_object_fields_fixed(&mut source, (&root).into(), names)
                .err()
                .unwrap();
            assert_eq!(new, old, "固定输出复用相同exact判据");
        }
    }

    #[test]
    fn verified_sorted_fields_match_native_on_exact_subset_and_error_fallbacks() {
        let mut nodes = MemoryNodes::new();
        let obj = write_value(
            &mut nodes,
            &Value::Object(vec![
                ("alpha".into(), Value::String("x".into())),
                ("first_known_cut".into(), Value::String("cut-1".into())),
                (
                    "first_known_generation".into(),
                    Value::Number(super::super::NumberToken::parse("1").unwrap()),
                ),
                (
                    "published_generation".into(),
                    Value::Number(super::super::NumberToken::parse("2").unwrap()),
                ),
                ("zeta".into(), Value::Bool(true)),
            ]),
        )
        .unwrap()
        .content_ref();
        let arr = write_value(&mut nodes, &Value::Array(vec![Value::Null]))
            .unwrap()
            .content_ref();
        let exact_names = [
            "zeta",
            "alpha",
            "published_generation",
            "first_known_cut",
            "first_known_generation",
        ];
        let exact_sorted = sorted_verified_field_keys(&exact_names);
        let base_exact =
            lookup_fields_native(&mut nodes, (&obj).into(), &exact_names, false).unwrap();
        let fast_exact =
            lookup_fields_verified_sorted_native(&mut nodes, (&obj).into(), &exact_sorted, false)
                .unwrap();
        for name in exact_names {
            assert_eq!(fast_exact.get(name), base_exact.get(name));
        }

        let sub_names = ["zeta", "alpha"];
        let sub_sorted = sorted_verified_field_keys(&sub_names);
        let base_sub = lookup_fields_native(&mut nodes, (&obj).into(), &sub_names, true).unwrap();
        let fast_sub =
            lookup_fields_verified_sorted_native(&mut nodes, (&obj).into(), &sub_sorted, true)
                .unwrap();
        for name in sub_names {
            assert_eq!(fast_sub.get(name), base_sub.get(name));
        }

        // 缺字段、多余键、非对象根均回退原判据并保持完全一致错误。
        let missing_sub = sorted_verified_field_keys(&["alpha", "missing"]);
        assert_eq!(
            lookup_fields_verified_sorted_native(&mut nodes, (&obj).into(), &missing_sub, true)
                .unwrap_err(),
            lookup_fields_native(&mut nodes, (&obj).into(), &["alpha", "missing"], true)
                .unwrap_err()
        );
        let short_exact = sorted_verified_field_keys(&["alpha", "zeta"]);
        assert_eq!(
            lookup_fields_verified_sorted_native(&mut nodes, (&obj).into(), &short_exact, false)
                .unwrap_err(),
            lookup_fields_native(&mut nodes, (&obj).into(), &["alpha", "zeta"], false).unwrap_err()
        );
        let wrong_exact_names = [
            "alpha",
            "missing",
            "first_known_cut",
            "first_known_generation",
            "published_generation",
        ];
        let wrong_exact = sorted_verified_field_keys(&wrong_exact_names);
        assert_eq!(
            lookup_fields_verified_sorted_native(&mut nodes, (&obj).into(), &wrong_exact, false)
                .unwrap_err(),
            lookup_fields_native(&mut nodes, (&obj).into(), &wrong_exact_names, false).unwrap_err()
        );
        let single_alpha = sorted_verified_field_keys(&["alpha"]);
        assert_eq!(
            lookup_fields_verified_sorted_native(&mut nodes, (&arr).into(), &single_alpha, true)
                .unwrap_err(),
            lookup_fields_native(&mut nodes, (&arr).into(), &["alpha"], true).unwrap_err()
        );
    }

    #[test]
    fn fixed_metadata_missing_errors_follow_consumption_order_not_schema_scan() {
        let mut nodes = MemoryNodes::new();
        let root = write_value(
            &mut nodes,
            &Value::Object(vec![("middle".into(), Value::Null)]),
        )
        .unwrap()
        .content_ref();
        let fields = lookup_object_metadata_fixed(
            &mut nodes,
            (&root).into(),
            &["after", "middle", "before"],
        )
        .unwrap();
        assert_eq!(fields.len(), 1);
        assert_eq!(fields.get_required("middle").unwrap().kind(), Kind::Null);
        for key in ["before", "after"] {
            assert_eq!(
                fields.get_required(key).unwrap_err(),
                field_missing_error(key)
            );
        }
        assert!(lookup_object_fields_fixed(
            &mut nodes,
            (&root).into(),
            &["after", "middle", "before"]
        )
        .is_err());
    }

    #[test]
    fn replace_object_field_edge_native_matches_rebuilt_object_and_rejects_bad_inputs() {
        struct CountingStore {
            nodes: MemoryNodes,
            puts: usize,
            fail_on_put: Option<usize>,
        }
        impl NodeSource for CountingStore {
            fn read(&mut self, d: &NodeDigest) -> Result<super::super::NodeRead, CodecError> {
                self.nodes.read(d)
            }
        }
        impl super::super::NodeSink for CountingStore {
            fn put(&mut self, d: NodeDigest, tag: u8, body: &[u8]) -> Result<(), CodecError> {
                self.puts += 1;
                if self.fail_on_put == Some(self.puts) {
                    return Err(CodecError::new("put_fail", "put err"));
                }
                self.nodes.put(d, tag, body)
            }
        }
        let mut nodes = MemoryNodes::new();
        let orig = write_value(
            &mut nodes,
            &Value::Object(vec![
                ("alpha".into(), Value::String("old".into())),
                ("beta".into(), Value::Null),
                ("gamma".into(), Value::Bool(true)),
            ]),
        )
        .unwrap()
        .content_ref();
        let replacement = write_value(&mut nodes, &Value::String("new".into())).unwrap();
        let expected = write_value(
            &mut nodes,
            &Value::Object(vec![
                ("alpha".into(), Value::String("old".into())),
                ("beta".into(), Value::String("new".into())),
                ("gamma".into(), Value::Bool(true)),
            ]),
        )
        .unwrap()
        .content_ref();
        let actual =
            replace_object_field_edge_native(&mut nodes, (&orig).into(), "beta", &replacement)
                .unwrap();
        assert_eq!(&*actual, &expected);

        let arr = write_value(&mut nodes, &Value::Array(vec![Value::Null]))
            .unwrap()
            .content_ref();
        let mut guarded = CountingStore {
            nodes: nodes.clone(),
            puts: 0,
            fail_on_put: None,
        };
        assert!(replace_object_field_edge_native(
            &mut guarded,
            (&orig).into(),
            "missing",
            &replacement,
        )
        .is_err());
        assert!(replace_object_field_edge_native(
            &mut guarded,
            (&arr).into(),
            "beta",
            &replacement,
        )
        .is_err());
        let missing_built = super::super::Built {
            digest: [0xee; 32],
            kind: Kind::Null,
            extent: None,
        };
        assert!(replace_object_field_edge_native(
            &mut guarded,
            (&orig).into(),
            "beta",
            &missing_built,
        )
        .is_err());
        let leaf_digest = super::super::frame(tag::SEQ_LEAF, &replacement.digest);
        super::super::NodeSink::put(
            &mut guarded.nodes,
            leaf_digest,
            tag::SEQ_LEAF,
            &replacement.digest,
        )
        .unwrap();
        let spoofed_leaf = super::super::Built {
            digest: leaf_digest,
            kind: Kind::String,
            extent: replacement.extent,
        };
        assert!(replace_object_field_edge_native(
            &mut guarded,
            (&orig).into(),
            "beta",
            &spoofed_leaf,
        )
        .is_err());
        let wrong_kind = super::super::Built {
            digest: replacement.digest,
            kind: Kind::Number,
            extent: replacement.extent,
        };
        assert!(replace_object_field_edge_native(
            &mut guarded,
            (&orig).into(),
            "beta",
            &wrong_kind,
        )
        .is_err());
        let wrong_extent = super::super::Built {
            digest: replacement.digest,
            kind: Kind::String,
            extent: Some(99),
        };
        assert!(replace_object_field_edge_native(
            &mut guarded,
            (&orig).into(),
            "beta",
            &wrong_extent,
        )
        .is_err());
        assert_eq!(guarded.puts, 0, "no puts");

        let mut failing = CountingStore {
            nodes,
            puts: 0,
            fail_on_put: Some(2),
        };
        let err =
            replace_object_field_edge_native(&mut failing, (&orig).into(), "beta", &replacement)
                .unwrap_err();
        assert_eq!(err.code, "put_fail");
        assert_eq!(failing.puts, 2);
    }

    #[cfg(feature = "s_allocation_json_testonly")]
    #[test]
    fn fixed_fields_owner_full_capacity_has_zero_global_allocations_and_zero_ledger_delta() {
        use crate::s_content::capture_allocation::{audit_json::tests::observed, OwnedBudget};
        let original = OwnedBudget::new(0);
        let foreign = OwnedBudget::new(0);
        assert!(!original.same_ledger(&foreign));
        let names = [
            "a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o",
        ];
        let before = original.snapshot();
        let ((), calls) = observed(|| {
            let mut fields = FixedFields::new(Some(&original)).unwrap();
            for (i, name) in names.iter().enumerate() {
                fields
                    .append(name, RefOwner::new(Kind::Null, [i as u8; 32], None))
                    .unwrap();
            }
            for (i, name) in names.iter().enumerate() {
                assert_eq!(fields.get(name).unwrap().digest(), [i as u8; 32]);
            }
            let moved = fields;
            assert_eq!(moved.len(), 15);
            drop(moved);
        });
        assert_eq!(calls, 0, "结果owner构造/满容量/读取/移动/释放均无堆分配");
        let after = original.snapshot();
        assert_eq!(after.allocation_attempts, before.allocation_attempts);
        assert_eq!(
            after.live_requested_layout_bytes,
            before.live_requested_layout_bytes
        );
        assert_eq!(
            after.peak_requested_layout_bytes,
            before.peak_requested_layout_bytes
        );
        assert_eq!(foreign.snapshot().allocation_attempts, 0);
        eprintln!("fixed_fields owner actual_global_allocations={calls} ledger_before={before:?} ledger_after={after:?}");
    }
}

/// #1488 与旧 path/refview 共核；原 reserve token 直接随 Plain 引用返回。
pub fn lookup_path_native(
    source: &mut dyn NodeSource,
    reference: RefView<'_>,
    path: &[PathStep],
) -> Result<super::capture_allocation::native_owned::NativeValue<ContentRef>, CodecError> {
    lookup_path_output(&mut CodecContext::Source(source), reference, path)
}
pub fn lookup_path_view_native(
    source: &mut dyn NodeSource,
    reference: RefView<'_>,
    path: &dyn PathView,
) -> Result<super::capture_allocation::native_owned::NativeValue<ContentRef>, CodecError> {
    lookup_path_view_output(&mut CodecContext::Source(source), reference, path, false)
}
pub fn lookup_optional_field_native(
    source: &mut dyn NodeSource,
    reference: RefView<'_>,
    name: &str,
) -> Result<Option<super::capture_allocation::native_owned::NativeValue<ContentRef>>, CodecError> {
    CodecContext::Source(source)
        .with_read_batch(|ctx| lookup_optional_field_output(ctx, reference, name))
}
pub fn lookup_array_items_native(
    source: &mut dyn NodeSource,
    reference: RefView<'_>,
) -> Result<
    super::CodecVec<super::capture_allocation::native_owned::NativeValue<ContentRef>>,
    CodecError,
> {
    lookup_array_output(&mut CodecContext::Source(source), reference)
}
pub fn replace_batch_placeholder_native(
    store: &mut dyn NodeStore,
    reference: RefView<'_>,
    path: &[PathStep],
    batch: &str,
) -> Result<super::capture_allocation::native_owned::NativeValue<ContentRef>, CodecError> {
    replace_output(&mut CodecContext::Store(store), reference, path, batch)
}

/// 仅接受同 store 刚构建的 `&Built` 边替换顶层对象字段。定位与形状核验先于任何写入。
#[doc(hidden)]
pub fn replace_object_field_edge_native(
    store: &mut dyn NodeStore,
    reference: RefView<'_>,
    field_name: &str,
    new_value: &super::Built,
) -> Result<super::capture_allocation::native_owned::NativeValue<ContentRef>, CodecError> {
    struct SingleField<'a>(&'a str);
    impl PathView for SingleField<'_> {
        fn len(&self) -> usize {
            1
        }
        fn step(&self, index: usize) -> Option<PathStepView<'_>> {
            (index == 0).then_some(PathStepView::Field(self.0))
        }
    }
    let mut ctx = CodecContext::Store(store);
    let operation_work = ctx.work_budget();
    let result = (|| {
        let descent = navigate_path_view(&mut ctx, reference, &SingleField(field_name), true)?;
        if descent.ancestors.len() != 1 {
            return Err(CodecError::new(
                code::VALUE_KIND,
                "top-level field replace depth mismatch".to_string(),
            ));
        }
        let Ancestor::Object {
            declared,
            branches,
            key,
        } = &descent.ancestors[0]
        else {
            return Err(CodecError::new(
                code::VALUE_KIND,
                "top-level target must be an object".to_string(),
            ));
        };
        let (actual_kind, actual_extent) = reference_header(&mut ctx, &new_value.digest)?;
        if actual_kind != new_value.kind || actual_extent != new_value.extent {
            return Err(CodecError::new(
                code::VALUE_KIND,
                "replacement built header mismatch".to_string(),
            ));
        }
        let mut field_body = [0u8; 64];
        field_body[..32].copy_from_slice(key);
        field_body[32..].copy_from_slice(&new_value.digest);
        let field = ctx.emit(tag::OBJECT_FIELD, &field_body)?;
        let leaf = ctx.emit(tag::SEQ_LEAF, &field)?;
        let fields = rebuild_sequence(&mut ctx, branches, leaf)?;
        let mut body = [0u8; 40];
        body[..8].copy_from_slice(&checked_frame_len(*declared)?);
        body[8..].copy_from_slice(&fields);
        let digest = ctx.emit(tag::OBJECT, &body)?;
        native_reference(&mut ctx, Kind::Object, digest, Some(*declared))
    })();
    if let Some(work) = operation_work {
        work.observe(&result);
    }
    result
}

pub fn lookup_fields_native(
    source: &mut dyn NodeSource,
    reference: RefView<'_>,
    names: &[&str],
    subset: bool,
) -> Result<super::capture_allocation::native_owned::NativeRefFields, CodecError> {
    object_fields_output(&mut CodecContext::Source(source), reference, names, !subset)
}

fn string_node_digest(name: &str) -> NodeDigest {
    let b = name.as_bytes();
    let root = super::bytes_root(b);
    let mut body = [0u8; 40];
    body[..8].copy_from_slice(&(b.len() as u64).to_be_bytes());
    body[8..].copy_from_slice(&root);
    super::frame(tag::STRING, &body)
}

fn sealed_meta_key_digests() -> &'static [NodeDigest; 3] {
    static META: std::sync::OnceLock<[NodeDigest; 3]> = std::sync::OnceLock::new();
    META.get_or_init(|| {
        [
            string_node_digest("first_known_cut"),
            string_node_digest("first_known_generation"),
            string_node_digest("published_generation"),
        ]
    })
}

#[doc(hidden)]
pub fn sorted_verified_field_keys<const N: usize>(
    names: &[&'static str; N],
) -> [(&'static str, NodeDigest); N] {
    let mut keys = *names;
    keys.sort_unstable();
    assert!(
        !keys.windows(2).any(|p| p[0] == p[1]),
        "duplicate field key"
    );
    std::array::from_fn(|i| (keys[i], string_node_digest(keys[i])))
}

/// 仅用于已在同一 ReadSnapshot 中完成 Public 闭包核验且无计费/预算/期限的对象字段读取。
/// 遇到任何键失配、未知键或长度不符均回退原 object_fields_output，保持逐位一致的首报错误。
#[doc(hidden)]
pub fn lookup_fields_verified_sorted_native(
    source: &mut dyn NodeSource,
    reference: RefView<'_>,
    sorted_keys: &[(&str, NodeDigest)],
    subset: bool,
) -> Result<super::capture_allocation::native_owned::NativeRefFields, CodecError> {
    CodecContext::Source(source).with_read_batch(|ctx| {
        object_fields_output_verified_sorted(ctx, reference, sorted_keys, !subset)
    })
}

fn object_fields_output_verified_sorted<'names>(
    source: &mut CodecContext<'_, '_>,
    reference: RefView<'_>,
    sorted_keys: &[(&'names str, NodeDigest)],
    exact: bool,
) -> Result<super::capture_allocation::native_owned::NativeRefFields, CodecError> {
    let fallback = |source: &mut CodecContext<'_, '_>| {
        let names: Vec<&'names str> = sorted_keys.iter().map(|(n, _)| *n).collect();
        object_fields_output(source, reference, &names, exact)
    };
    if sorted_keys.len() > 24
        || source.work_budget().is_some()
        || source.budget().is_some()
        || source.preserve_sequence_read_trace()
    {
        return fallback(source);
    }
    let node = navigate_view(source, reference, &[], false)?;
    if node.tag != tag::OBJECT {
        return Err(step_kind_error("对象字段集", "0x06 对象", node.tag));
    }
    let count = framed_len(&node.body, "对象")?;
    if exact && count != sorted_keys.len() as u64 {
        return Err(sequence_shape_error("对象字段数与固定 exact 清单不同"));
    }
    let meta_digests = if !exact {
        Some(sealed_meta_key_digests())
    } else {
        None
    };
    let mut result = super::capture_allocation::native_owned::NativeRefFields::default();
    let mut stack = [(NodeDigest::default(), 0u64); 64];
    let mut sp = 1usize;
    stack[0] = (digest_at(&node.body, 8), count);
    let mut at = 0usize;
    while sp > 0 {
        sp -= 1;
        let (digest, count) = stack[sp];
        match read_seq_node(source, &digest, count)? {
            SeqNode::Empty => {}
            SeqNode::Branch { k, left, right } => {
                if sp + 2 > stack.len() {
                    return fallback(source);
                }
                stack[sp] = (right, count - k);
                stack[sp + 1] = (left, k);
                sp += 2;
            }
            SeqNode::Leaf(field) => {
                let (key, value) = read_field(source, &field)?;
                let expected = if exact {
                    let Some((exp_name, exp_digest)) = sorted_keys.get(at) else {
                        return Err(sequence_shape_error("字段超出清单"));
                    };
                    if key != *exp_digest {
                        return fallback(source);
                    }
                    *exp_name
                } else if at < sorted_keys.len() && key == sorted_keys[at].1 {
                    sorted_keys[at].0
                } else if meta_digests.is_some_and(|m| m.contains(&key)) {
                    continue;
                } else {
                    return fallback(source);
                };
                let (kind, extent) = reference_header(source, &value)?;
                let reference = native_reference(source, kind, value, extent)?;
                result.append_reserved(expected, reference, None, None)?;
                at += 1;
            }
        }
    }
    if at != sorted_keys.len() {
        return fallback(source);
    }
    Ok(result)
}

#[doc(hidden)]
pub enum VerifiedObjectSemantic {
    Shape([NodeDigest; 12]),
    Typed([NodeDigest; 7]),
}

fn read_object_field_digests_sorted<const N: usize>(
    ctx: &mut CodecContext<'_, '_>,
    root: NodeDigest,
    count: u64,
    sorted_keys: &[(&str, NodeDigest); N],
) -> Result<Option<[NodeDigest; N]>, CodecError> {
    let meta_digests = sealed_meta_key_digests();
    let mut out = [NodeDigest::default(); N];
    let mut stack = [(NodeDigest::default(), 0u64); 64];
    let mut sp = 1usize;
    stack[0] = (root, count);
    let mut at = 0usize;
    while sp > 0 {
        sp -= 1;
        let (digest, cnt) = stack[sp];
        match read_seq_node(ctx, &digest, cnt)? {
            SeqNode::Empty => {}
            SeqNode::Branch { k, left, right } => {
                if sp + 2 > stack.len() {
                    return Ok(None);
                }
                stack[sp] = (right, cnt - k);
                stack[sp + 1] = (left, k);
                sp += 2;
            }
            SeqNode::Leaf(field) => {
                let (key, value) = read_field(ctx, &field)?;
                if at < N && key == sorted_keys[at].1 {
                    out[at] = value;
                    at += 1;
                } else if meta_digests.contains(&key) {
                    continue;
                } else {
                    return Ok(None);
                }
            }
        }
    }
    if at != N {
        return Ok(None);
    }
    Ok(Some(out))
}

/// 仅用于已在同一 ReadSnapshot 中完成 Public 闭包核验且无计费/预算/期限的定长 exact 对象字段摘要读取。
/// 只遍历对象字段序列并按已排序键摘要校验，直接返回 `[NodeDigest; N]`；
/// 不读任何值节点头部、不分配 hex 字符串或字段表；任一不匹配回退 `Ok(None)`。
#[doc(hidden)]
pub fn lookup_exact_field_digests_verified<const N: usize>(
    source: &mut dyn NodeSource,
    object_digest: &NodeDigest,
    sorted_keys: &[(&str, NodeDigest); N],
) -> Result<Option<[NodeDigest; N]>, CodecError> {
    let mut ctx = CodecContext::Source(source);
    if ctx.work_budget().is_some() || ctx.budget().is_some() || ctx.preserve_sequence_read_trace() {
        return Ok(None);
    }
    ctx.with_read_batch(|ctx| {
        let Some((count, root)) = ctx.with_read_slice(object_digest, |node_tag, body| {
            if node_tag != tag::OBJECT {
                return Ok(None);
            }
            let count = framed_len(body, "对象")?;
            if count != N as u64 {
                return Ok(None);
            }
            Ok(Some((count, digest_at(body, 8))))
        })?
        else {
            return Ok(None);
        };
        let mut out = [NodeDigest::default(); N];
        let mut stack = [(NodeDigest::default(), 0u64); 64];
        let mut sp = 1usize;
        stack[0] = (root, count);
        let mut at = 0usize;
        while sp > 0 {
            sp -= 1;
            let (digest, cnt) = stack[sp];
            match read_seq_node(ctx, &digest, cnt)? {
                SeqNode::Empty => {}
                SeqNode::Branch { k, left, right } => {
                    if sp + 2 > stack.len() {
                        return Ok(None);
                    }
                    stack[sp] = (right, cnt - k);
                    stack[sp + 1] = (left, k);
                    sp += 2;
                }
                SeqNode::Leaf(field) => {
                    if at >= N {
                        return Ok(None);
                    }
                    let (key, value) = read_field(ctx, &field)?;
                    if key != sorted_keys[at].1 {
                        return Ok(None);
                    }
                    out[at] = value;
                    at += 1;
                }
            }
        }
        if at != N {
            return Ok(None);
        }
        Ok(Some(out))
    })
}

/// 仅用于已在同一 ReadSnapshot 中完成 Public 闭包核验且无计费/预算/期限的对象语义摘要读取。
/// 只读对象节点与字段映射（不读 12/7 个值节点头部、不分配 hex 字符串）；任一不匹配回退原路径。
#[doc(hidden)]
pub fn lookup_object_semantic_digests_verified(
    source: &mut dyn NodeSource,
    object_digest: &NodeDigest,
    shape_keys: &[(&str, NodeDigest); 12],
    typed_keys: &[(&str, NodeDigest); 7],
) -> Result<Option<VerifiedObjectSemantic>, CodecError> {
    let mut ctx = CodecContext::Source(source);
    if ctx.work_budget().is_some() || ctx.budget().is_some() || ctx.preserve_sequence_read_trace() {
        return Ok(None);
    }
    ctx.with_read_batch(|ctx| {
        let Some((count, root)) = ctx.with_read_slice(object_digest, |node_tag, body| {
            if node_tag != tag::OBJECT {
                return Ok(None);
            }
            let count = framed_len(body, "对象")?;
            Ok(Some((count, digest_at(body, 8))))
        })?
        else {
            return Ok(None);
        };
        match count {
            15 => Ok(
                read_object_field_digests_sorted(ctx, root, count, shape_keys)?
                    .map(VerifiedObjectSemantic::Shape),
            ),
            10 => Ok(
                read_object_field_digests_sorted(ctx, root, count, typed_keys)?
                    .map(VerifiedObjectSemantic::Typed),
            ),
            _ => Ok(None),
        }
    })
}

/// #1488 原 content_ref_ctx 共核；不经过擦除许可的旧 ContentRef 返回口。
pub fn content_ref_of_native(
    source: &mut dyn NodeSource,
    root: &str,
) -> Result<super::capture_allocation::native_owned::NativeValue<ContentRef>, CodecError> {
    let (reference, permit) = super::content_ref_reserved(&mut CodecContext::Source(source), root)?;
    Ok(super::capture_allocation::native_owned::NativeValue::from_reserved(reference, permit))
}

/// 每次只交出一个成员；调用者完成业务检查后再借用同一来源推进。
/// 已读序列节点只活在深度有界的遍历栈内，不保存成员或节点正文。
pub struct NativeArrayCursor {
    stack: WorkVec<(SeqNode, u64)>,
    root: Option<(NodeDigest, u64)>,
    index: u64,
    count: u64,
}

impl NativeArrayCursor {
    pub fn new(source: &mut dyn NodeSource, reference: RefView<'_>) -> Result<Self, CodecError> {
        let mut source = CodecContext::Source(source);
        let work = source.work_budget();
        let result = (|| {
            let node = navigate_view(&mut source, reference, &[], false)?;
            if node.tag != tag::ARRAY {
                return Err(step_kind_error("index", "0x05 数组", node.tag));
            }
            let count = framed_len(&node.body, "数组")?;
            let root = digest_at(&node.body, 8);
            Ok(Self {
                stack: WorkVec::new_work(work.as_ref()),
                root: Some((root, count)),
                index: 0,
                count,
            })
        })();
        if let Some(work) = work {
            work.observe(&result);
        }
        result
    }

    pub fn next(
        &mut self,
        source: &mut dyn NodeSource,
    ) -> Result<Option<super::capture_allocation::native_owned::NativeValue<ContentRef>>, CodecError>
    {
        self.next_with_prefix(source, &[])
    }

    pub fn next_with_prefix(
        &mut self,
        source: &mut dyn NodeSource,
        prefix: &[PathStep],
    ) -> Result<Option<super::capture_allocation::native_owned::NativeValue<ContentRef>>, CodecError>
    {
        let mut source = CodecContext::Source(source);
        let work = source.work_budget();
        let result = self.next_inner(&mut source, prefix);
        if let Some(work) = work {
            work.observe(&result);
        }
        result
    }

    fn next_inner(
        &mut self,
        source: &mut CodecContext<'_, '_>,
        prefix: &[PathStep],
    ) -> Result<Option<super::capture_allocation::native_owned::NativeValue<ContentRef>>, CodecError>
    {
        if self.index == self.count {
            return Ok(None);
        }
        // 与 Index 相同，在读取当前元素的序列路径之前执行停止门。
        source.before_path_index(prefix, self.index)?;
        if let Some((root, count)) = self.root.take() {
            self.stack
                .push((read_seq_node(source, &root, count)?, count))?;
        }
        while let Some((node, count)) = self.stack.pop() {
            match node {
                SeqNode::Empty => return Err(index_range_error(self.index, self.count)),
                SeqNode::Branch { k, left, right } => {
                    // 保留 descend_seq 先核左右直接子节点的拒绝顺序，但不重复读祖先。
                    let left = read_seq_node(source, &left, k)?;
                    let right = read_seq_node(source, &right, count - k)?;
                    self.stack.push((right, count - k))?;
                    self.stack.push((left, k))?;
                }
                SeqNode::Leaf(value) => {
                    let (kind, extent) = source.with_read_slice(&value, |t, body| {
                        if is_sequence_tag(t) {
                            return Err(sequence_shape_error(format!(
                                "元素序列的叶不能又是序列节点（tag={t:02x}）"
                            )));
                        }
                        let kind =
                            Kind::from_tag(t).ok_or_else(|| unsupported_value_tag_error(t))?;
                        let extent = header_extent(t, body)?;
                        Ok((kind, extent))
                    })?;
                    let member = native_reference(source, kind, value, extent)?;
                    self.index += 1;
                    return Ok(Some(member));
                }
            }
        }
        Err(index_range_error(self.index, self.count))
    }

    /// 仅用于已在同一不可变快照中通过完整闭合核验且无计费/预算/期限的数组游标构造：
    /// 直接从数组节点摘要打开流式游标，免构造外层 ContentRef 文本；非数组或存在预算/追踪时返回 `Ok(None)`。
    #[doc(hidden)]
    pub fn new_from_digest_verified(
        source: &mut dyn NodeSource,
        array_digest: &NodeDigest,
    ) -> Result<Option<Self>, CodecError> {
        let mut ctx = CodecContext::Source(source);
        if ctx.work_budget().is_some()
            || ctx.budget().is_some()
            || ctx.preserve_sequence_read_trace()
        {
            return Ok(None);
        }
        let Some((count, root)) = ctx.with_read_slice(array_digest, |node_tag, body| {
            if node_tag != tag::ARRAY {
                return Ok(None);
            }
            Ok(Some((framed_len(body, "数组")?, digest_at(body, 8))))
        })?
        else {
            return Ok(None);
        };
        Ok(Some(Self {
            stack: WorkVec::new_work(None),
            root: Some((root, count)),
            index: 0,
            count,
        }))
    }

    /// 仅用于已在同一不可变快照中通过完整闭合核验且无计费/预算/期限的数组遍历：
    /// 交出下一个叶值摘要，避免对已缓存成员重复读取对象头或构造 ContentRef 文本。
    #[doc(hidden)]
    pub fn next_leaf_digest(
        &mut self,
        source: &mut dyn NodeSource,
    ) -> Result<Option<NodeDigest>, CodecError> {
        let mut ctx = CodecContext::Source(source);
        if self.index == self.count {
            return Ok(None);
        }
        ctx.before_path_index(&[], self.index)?;
        ctx.with_read_batch(|source| {
            if let Some((root, count)) = self.root.take() {
                self.stack
                    .push((read_seq_node(source, &root, count)?, count))?;
            }
            while let Some((node, count)) = self.stack.pop() {
                match node {
                    SeqNode::Empty => return Err(index_range_error(self.index, self.count)),
                    SeqNode::Branch { k, left, right } => {
                        let left = read_seq_node(source, &left, k)?;
                        let right = read_seq_node(source, &right, count - k)?;
                        self.stack.push((right, count - k))?;
                        self.stack.push((left, k))?;
                    }
                    SeqNode::Leaf(value) => {
                        self.index += 1;
                        return Ok(Some(value));
                    }
                }
            }
            Err(index_range_error(self.index, self.count))
        })
    }

    /// 仅用于无预算/无期限/无 `before_path_index` 回调的已核数组：单次只读批内顺序收集全部叶摘要。
    #[doc(hidden)]
    pub fn collect_leaf_digests(
        source: &mut dyn NodeSource,
        array: RefView<'_>,
    ) -> Result<Vec<NodeDigest>, CodecError> {
        {
            let ctx = CodecContext::Source(source);
            if ctx.work_budget().is_some()
                || ctx.budget().is_some()
                || ctx.preserve_sequence_read_trace()
            {
                return Err(CodecError::new(
                    code::SOURCE,
                    "collect_leaf_digests 仅支持无预算无追踪只读源",
                ));
            }
        }
        let mut cursor = Self::new(source, array)?;
        let cap = usize::try_from(cursor.count).unwrap_or(0).min(4096);
        let mut out = Vec::with_capacity(cap);
        if cursor.count == 0 {
            return Ok(out);
        }
        let mut ctx = CodecContext::Source(source);
        ctx.with_read_batch(|source| {
            if let Some((root, count)) = cursor.root.take() {
                cursor
                    .stack
                    .push((read_seq_node(source, &root, count)?, count))?;
            }
            while cursor.index < cursor.count {
                let Some((node, count)) = cursor.stack.pop() else {
                    return Err(index_range_error(cursor.index, cursor.count));
                };
                match node {
                    SeqNode::Empty => return Err(index_range_error(cursor.index, cursor.count)),
                    SeqNode::Branch { k, left, right } => {
                        let left = read_seq_node(source, &left, k)?;
                        let right = read_seq_node(source, &right, count - k)?;
                        cursor.stack.push((right, count - k))?;
                        cursor.stack.push((left, k))?;
                    }
                    SeqNode::Leaf(value) => {
                        cursor.index += 1;
                        out.push(value);
                    }
                }
            }
            Ok(())
        })?;
        Ok(out)
    }
}

fn read_exact_fields<const N: usize>(
    ctx: &mut CodecContext<'_, '_>,
    root: NodeDigest,
    count: u64,
    keys: &[(&str, NodeDigest); N],
) -> Result<Option<[NodeDigest; N]>, CodecError> {
    let mut out = [NodeDigest::default(); N];
    let mut stack = [(NodeDigest::default(), 0u64); 64];
    let mut sp = 1usize;
    stack[0] = (root, count);
    let mut at = 0usize;
    while sp > 0 {
        sp -= 1;
        let (digest, cnt) = stack[sp];
        match read_seq_node(ctx, &digest, cnt)? {
            SeqNode::Empty => {}
            SeqNode::Branch { k, left, right } => {
                if sp + 2 > stack.len() {
                    return Ok(None);
                }
                stack[sp] = (right, cnt - k);
                stack[sp + 1] = (left, k);
                sp += 2;
            }
            SeqNode::Leaf(field_digest) => {
                if at >= N {
                    return Ok(None);
                }
                let expected_key = keys[at].1;
                let Some(val_digest) = ctx.with_read_slice(&field_digest, |ft, fbody| {
                    if ft != tag::OBJECT_FIELD || fbody.len() != 64 {
                        return Ok(None);
                    }
                    if digest_at(fbody, 0) != expected_key {
                        return Ok(None);
                    }
                    Ok(Some(digest_at(fbody, 32)))
                })?
                else {
                    return Ok(None);
                };
                out[at] = val_digest;
                at += 1;
            }
        }
    }
    Ok((at == N).then_some(out))
}

/// 仅用于已通过 Public 闭包核验的形态/类型对象：单次只读批内按 15/10 字段精确读取全部值摘要。
#[doc(hidden)]
pub fn lookup_exact_field_digests_either_verified<const A: usize, const B: usize>(
    source: &mut dyn NodeSource,
    object_digest: &NodeDigest,
    keys_a: &[(&str, NodeDigest); A],
    keys_b: &[(&str, NodeDigest); B],
) -> Result<Option<Result<[NodeDigest; A], [NodeDigest; B]>>, CodecError> {
    let mut ctx = CodecContext::Source(source);
    if ctx.work_budget().is_some() || ctx.budget().is_some() || ctx.preserve_sequence_read_trace() {
        return Ok(None);
    }
    ctx.with_read_batch(|ctx| {
        let Some((count, root)) = ctx.with_read_slice(object_digest, |node_tag, body| {
            if node_tag != tag::OBJECT {
                return Ok(None);
            }
            let count = framed_len(body, "对象")?;
            Ok(Some((count, digest_at(body, 8))))
        })?
        else {
            return Ok(None);
        };
        if count == A as u64 {
            if let Some(out) = read_exact_fields(ctx, root, count, keys_a)? {
                return Ok(Some(Ok(out)));
            }
        }
        if count == B as u64 {
            if let Some(out) = read_exact_fields(ctx, root, count, keys_b)? {
                return Ok(Some(Err(out)));
            }
        }
        Ok(None)
    })
}

/// 仅用于配合 `NativeArrayCursor::next_leaf_digest` 在缓存未命中时补读已核叶值头并构造规范引用。
#[doc(hidden)]
pub fn verified_member_ref_from_digest(
    source: &mut dyn NodeSource,
    value: NodeDigest,
) -> Result<ContentRef, CodecError> {
    let mut source = CodecContext::Source(source);
    let (kind, extent) = source.with_read_slice(&value, |t, body| {
        if is_sequence_tag(t) {
            return Err(sequence_shape_error(format!(
                "元素序列的叶不能又是序列节点（tag={t:02x}）"
            )));
        }
        let kind = Kind::from_tag(t).ok_or_else(|| unsupported_value_tag_error(t))?;
        let extent = header_extent(t, body)?;
        Ok((kind, extent))
    })?;
    Ok(ContentRef {
        format: super::CONTENT_FORMAT.into(),
        root: super::root_string(&value),
        kind,
        extent,
    })
}

#[cfg(all(test, not(feature = "s_economic_slim_lib_testonly")))]
mod s4_local_descent_tests {
    use super::super::{write_value, MemoryNodes, NodeRead, NodeSink, Value};
    use super::*;

    struct Observed {
        nodes: MemoryNodes,
        trace: Vec<NodeDigest>,
        faults: Vec<(NodeDigest, u8)>,
    }
    impl NodeSource for Observed {
        fn read(&mut self, digest: &NodeDigest) -> Result<NodeRead, CodecError> {
            self.trace.push(*digest);
            match self
                .faults
                .iter()
                .find(|(d, _)| d == digest)
                .map(|(_, f)| *f)
            {
                Some(0) => Ok(NodeRead::Missing),
                Some(1) => Ok(NodeRead::Found {
                    tag: tag::NULL,
                    body: vec![1],
                }),
                Some(_) => Err(CodecError::new("descent_source_error", root_string(digest))),
                None => self.nodes.read(digest),
            }
        }
    }
    fn source(nodes: &MemoryNodes, faults: &[(NodeDigest, u8)]) -> Observed {
        Observed {
            nodes: nodes.clone(),
            trace: Vec::new(),
            faults: faults.to_vec(),
        }
    }
    type Outcome = Result<(Vec<(u64, NodeDigest, NodeDigest, bool)>, NodeDigest), CodecError>;
    fn descent(s: &mut Observed, root: &NodeDigest, n: u64, index: u64, legacy: bool) -> Outcome {
        let ctx = &mut CodecContext::Source(s);
        let result = if legacy {
            legacy_descend_seq(ctx, root, n, index)
        } else {
            descend_seq(ctx, root, n, index)
        };
        result.map(|(frames, leaf)| {
            (
                frames
                    .iter()
                    .map(|f| (f.n, f.left, f.right, f.went_left))
                    .collect(),
                leaf,
            )
        })
    }
    fn compare(nodes: &MemoryNodes, root: &NodeDigest, n: u64, faults: &[(NodeDigest, u8)]) {
        for index in 0..=n {
            let mut old = source(nodes, faults);
            let mut new = source(nodes, faults);
            let expected = descent(&mut old, root, n, index, true);
            let actual = descent(&mut new, root, n, index, false);
            assert_eq!(actual, expected, "n={n} index={index} faults={faults:?}");
            if let Ok((frames, _)) = actual {
                assert_eq!(old.trace.len() - new.trace.len(), frames.len());
                if faults.is_empty() && index == 0 {
                    eprintln!(
                        "DESCENT_READS n={n} index={index} before={} after={}",
                        old.trace.len(),
                        new.trace.len()
                    );
                }
            }
        }
        for right in [false, true] {
            let mut old = source(nodes, faults);
            let mut new = source(nodes, faults);
            let expected =
                legacy_boundary_leaf(&mut CodecContext::Source(&mut old), root, n, right);
            let actual = boundary_leaf(&mut CodecContext::Source(&mut new), root, n, right);
            assert_eq!(actual, expected, "n={n} right={right} faults={faults:?}");
            if n > 1 && actual.is_ok() {
                assert!(new.trace.len() < old.trace.len());
            }
        }
    }
    #[test]
    fn s4_local_descent_matches_legacy_missing_corrupt_source_and_boundaries() {
        for n in [0u64, 1, 2, 3, 31, 32, 33, 65] {
            let mut nodes = MemoryNodes::new();
            let values = (0..n)
                .map(|i| {
                    if i % 3 == 0 {
                        Value::Null
                    } else {
                        Value::string(format!("item-{i}"))
                    }
                })
                .collect();
            let built = write_value(&mut nodes, &Value::Array(values)).unwrap();
            let (_, body) = nodes.get(&built.digest).unwrap();
            let root = digest_at(body, 8);
            compare(&nodes, &root, n, &[]);
            for (digest, _, _) in nodes.iter() {
                for fault in 0..3 {
                    compare(&nodes, &root, n, &[(*digest, fault)]);
                }
            }
            if n > 1 {
                let (_, body) = nodes.get(&root).unwrap();
                let left = digest_at(body, 8);
                let right = digest_at(body, 40);
                // 两侧同时坏：即使目标在右边，也必须保留左侧的第一错误。
                for (a, b) in [(0, 1), (1, 0), (2, 0)] {
                    compare(&nodes, &root, n, &[(left, a), (right, b)]);
                }
            }
        }
    }
    fn put(nodes: &mut MemoryNodes, tag: u8, body: &[u8]) -> NodeDigest {
        let digest = frame(tag, body);
        nodes.put(digest, tag, body).unwrap();
        digest
    }
    #[test]
    fn s4_local_descent_preserves_valid_digest_shape_and_role_rejections() {
        let mut nodes = MemoryNodes::new();
        let empty = put(&mut nodes, tag::SEQ_EMPTY, &[]);
        let value = put(&mut nodes, tag::NULL, &[]);
        let leaf = put(&mut nodes, tag::SEQ_LEAF, &value);
        let sequence_leaf = put(&mut nodes, tag::SEQ_LEAF, &empty);
        let short = put(&mut nodes, tag::SEQ_LEAF, &[0; 31]);
        for child in [empty, value, sequence_leaf, short] {
            let body = [2u64.to_be_bytes().as_slice(), &child, &leaf].concat();
            let root = put(&mut nodes, tag::SEQ_BRANCH, &body);
            compare(&nodes, &root, 2, &[]);
        }
        let body = [3u64.to_be_bytes().as_slice(), &leaf, &leaf].concat();
        let wrong_count = put(&mut nodes, tag::SEQ_BRANCH, &body);
        compare(&nodes, &wrong_count, 2, &[]);
        compare(&nodes, &wrong_count, 3, &[]);
    }

    fn legacy_descend_seq(
        source: &mut CodecContext<'_, '_>,
        root: &NodeDigest,
        count: u64,
        index: u64,
    ) -> Result<(WorkVec<BranchFrame>, NodeDigest), CodecError> {
        if index >= count {
            return Err(index_range_error(index, count));
        }
        let budget = source.work_budget();
        let mut branches: WorkVec<BranchFrame> = WorkVec::new_work(budget.as_ref());
        let mut digest = *root;
        let mut at = index;
        let mut n = count;
        loop {
            match read_seq_node(source, &digest, n)? {
                SeqNode::Empty => return Err(index_range_error(index, count)),
                SeqNode::Leaf(leaf) => {
                    // 叶本身若是序列节点，规范分解就已被破坏（与 verify 同口径）。
                    let (t, _body) = source.read(&leaf)?;
                    if is_sequence_tag(t) {
                        return Err(sequence_shape_error(format!(
                            "元素序列的叶不能又是序列节点（tag={t:02x}）"
                        )));
                    }
                    return Ok((branches, leaf));
                }
                SeqNode::Branch { k, left, right } => {
                    check_branch_children(source, &left, &right, n, k)?;
                    if at < k {
                        branches.push(BranchFrame {
                            n,
                            left,
                            right,
                            went_left: true,
                        })?;
                        digest = left;
                        n = k;
                    } else {
                        branches.push(BranchFrame {
                            n,
                            left,
                            right,
                            went_left: false,
                        })?;
                        digest = right;
                        at -= k;
                        n -= k;
                    }
                }
            }
        }
    }

    /// 沿 k 规则下行到最左（`right=false`）／最右（`right=true`）叶。
    fn legacy_boundary_leaf(
        source: &mut CodecContext<'_, '_>,
        root: &NodeDigest,
        count: u64,
        right: bool,
    ) -> Result<NodeDigest, CodecError> {
        let mut digest = *root;
        let mut n = count;
        loop {
            match read_seq_node(source, &digest, n)? {
                SeqNode::Empty => {
                    return Err(sequence_shape_error(
                        "边界下行遇到空序列（期望叶数 ≥ 1）".to_string(),
                    ))
                }
                SeqNode::Leaf(leaf) => return Ok(leaf),
                SeqNode::Branch {
                    k,
                    left,
                    right: right_digest,
                } => {
                    check_branch_children(source, &left, &right_digest, n, k)?;
                    if right {
                        digest = right_digest;
                        n -= k;
                    } else {
                        digest = left;
                        n = k;
                    }
                }
            }
        }
    }

    struct TraceFlagSource {
        nodes: MemoryNodes,
        preserve_trace: bool,
        reads: Vec<NodeDigest>,
    }
    impl NodeSource for TraceFlagSource {
        fn read(&mut self, digest: &NodeDigest) -> Result<NodeRead, CodecError> {
            self.reads.push(*digest);
            self.nodes.read(digest)
        }
        fn preserve_sequence_read_trace(&self) -> bool {
            self.preserve_trace
        }
    }

    #[test]
    fn lookup_exact_field_digests_verified_skips_value_reads_and_falls_back_on_mismatch() {
        let mut nodes = MemoryNodes::new();
        let va = write_value(&mut nodes, &Value::string("alpha")).unwrap();
        let vb = write_value(&mut nodes, &Value::string("beta")).unwrap();
        let vc = write_value(&mut nodes, &Value::Null).unwrap();
        let obj = write_value(
            &mut nodes,
            &Value::Object(vec![
                ("c".into(), Value::Edge(vc.digest)),
                ("a".into(), Value::Edge(va.digest)),
                ("b".into(), Value::Edge(vb.digest)),
            ]),
        )
        .unwrap();
        let arr = write_value(
            &mut nodes,
            &Value::Array(vec![Value::Edge(va.digest), Value::Edge(vb.digest)]),
        )
        .unwrap();

        let keys_abc = sorted_verified_field_keys(&["c", "a", "b"]);
        let mut src = TraceFlagSource {
            nodes: nodes.clone(),
            preserve_trace: false,
            reads: Vec::new(),
        };
        let got = lookup_exact_field_digests_verified(&mut src, &obj.digest, &keys_abc)
            .unwrap()
            .expect("exact 3-field match");
        assert_eq!(got, [va.digest, vb.digest, vc.digest]);
        assert!(
            !src.reads.contains(&va.digest)
                && !src.reads.contains(&vb.digest)
                && !src.reads.contains(&vc.digest),
            "must not read value headers on exact field digest path"
        );

        let keys_ab = sorted_verified_field_keys(&["a", "b"]);
        assert_eq!(
            lookup_exact_field_digests_verified(&mut src, &obj.digest, &keys_ab).unwrap(),
            None
        );
        let keys_wrong = sorted_verified_field_keys(&["a", "b", "d"]);
        assert_eq!(
            lookup_exact_field_digests_verified(&mut src, &obj.digest, &keys_wrong).unwrap(),
            None
        );
        assert_eq!(
            lookup_exact_field_digests_verified(&mut src, &arr.digest, &keys_abc).unwrap(),
            None
        );

        src.preserve_trace = true;
        assert_eq!(
            lookup_exact_field_digests_verified(&mut src, &obj.digest, &keys_abc).unwrap(),
            None
        );
    }

    #[test]
    fn native_array_cursor_from_digest_streams_without_reading_leaf_values() {
        let mut nodes = MemoryNodes::new();
        let v0 = write_value(&mut nodes, &Value::string("x")).unwrap();
        let v1 = write_value(&mut nodes, &Value::string("y")).unwrap();
        let arr = write_value(
            &mut nodes,
            &Value::Array(vec![Value::Edge(v0.digest), Value::Edge(v1.digest)]),
        )
        .unwrap();
        let obj = write_value(&mut nodes, &Value::Object(vec![])).unwrap();

        let mut src = TraceFlagSource {
            nodes: nodes.clone(),
            preserve_trace: false,
            reads: Vec::new(),
        };
        let mut cur = NativeArrayCursor::new_from_digest_verified(&mut src, &arr.digest)
            .unwrap()
            .expect("valid array cursor");
        let mut got = Vec::new();
        while let Some(d) = cur.next_leaf_digest(&mut src).unwrap() {
            got.push(d);
        }
        assert_eq!(got, vec![v0.digest, v1.digest]);
        assert!(
            !src.reads.contains(&v0.digest) && !src.reads.contains(&v1.digest),
            "streaming digest cursor must not read leaf value nodes"
        );

        assert!(
            NativeArrayCursor::new_from_digest_verified(&mut src, &obj.digest)
                .unwrap()
                .is_none()
        );
        src.preserve_trace = true;
        assert!(
            NativeArrayCursor::new_from_digest_verified(&mut src, &arr.digest)
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn collect_leaf_digests_and_either_verified_fields_match_and_fail_closed() {
        let mut nodes = MemoryNodes::new();
        let v0 = write_value(&mut nodes, &Value::string("x")).unwrap();
        let v1 = write_value(&mut nodes, &Value::string("y")).unwrap();
        let v2 = write_value(&mut nodes, &Value::string("z")).unwrap();
        let empty = write_value(&mut nodes, &Value::Array(vec![])).unwrap();
        let multi = write_value(
            &mut nodes,
            &Value::Array(vec![
                Value::Edge(v0.digest),
                Value::Edge(v1.digest),
                Value::Edge(v2.digest),
            ]),
        )
        .unwrap();
        let obj_a = write_value(
            &mut nodes,
            &Value::Object(vec![
                ("a".into(), Value::Edge(v0.digest)),
                ("b".into(), Value::Edge(v1.digest)),
                ("c".into(), Value::Edge(v2.digest)),
            ]),
        )
        .unwrap();
        let obj_b = write_value(
            &mut nodes,
            &Value::Object(vec![
                ("k1".into(), Value::Edge(v1.digest)),
                ("k2".into(), Value::Edge(v2.digest)),
            ]),
        )
        .unwrap();
        let mut src = TraceFlagSource {
            nodes,
            preserve_trace: false,
            reads: Vec::new(),
        };
        let empty_ref = empty.content_ref();
        assert_eq!(
            NativeArrayCursor::collect_leaf_digests(&mut src, (&empty_ref).into()).unwrap(),
            Vec::<NodeDigest>::new()
        );
        let multi_ref = multi.content_ref();
        assert_eq!(
            NativeArrayCursor::collect_leaf_digests(&mut src, (&multi_ref).into()).unwrap(),
            vec![v0.digest, v1.digest, v2.digest]
        );
        assert!(
            !src.reads.contains(&v0.digest)
                && !src.reads.contains(&v1.digest)
                && !src.reads.contains(&v2.digest)
        );
        let keys_a = sorted_verified_field_keys(&["a", "b", "c"]);
        let keys_b = sorted_verified_field_keys(&["k1", "k2"]);
        assert_eq!(
            lookup_exact_field_digests_either_verified(&mut src, &obj_a.digest, &keys_a, &keys_b)
                .unwrap(),
            Some(Ok([v0.digest, v1.digest, v2.digest]))
        );
        assert_eq!(
            lookup_exact_field_digests_either_verified(&mut src, &obj_b.digest, &keys_a, &keys_b)
                .unwrap(),
            Some(Err([v1.digest, v2.digest]))
        );
        assert_eq!(
            lookup_exact_field_digests_either_verified(&mut src, &multi.digest, &keys_a, &keys_b)
                .unwrap(),
            None
        );
        src.preserve_trace = true;
        assert_eq!(
            NativeArrayCursor::collect_leaf_digests(&mut src, (&multi_ref).into())
                .unwrap_err()
                .code(),
            code::SOURCE
        );
        assert_eq!(
            lookup_exact_field_digests_either_verified(&mut src, &obj_a.digest, &keys_a, &keys_b)
                .unwrap(),
            None
        );
    }
}
