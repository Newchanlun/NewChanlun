# FM-14：把穷举完备性限定在真正有限的输入上

**建议冻结：区间在 Fin (2*n+1) 上查，结果靠已出现端点的共同小表传回；段在有限的方向、来源骨架上用 Fin (4*n) 查。** 区间沿用受锁压缩器，段不为没有用到的第 4n+1 个格点支付枚举成本。下列证明都是任务草稿，未改入库声明。

## 原归约解决了哪一半

原 SameOrderType 的四种比较足以恢复有序列表的全部端点弱序，包括相等；原 hΦ 一旦已有，配合 compress_sameOrderType 和 length_eq，原归约在 Type 0 上成立。缺的是如何从实际使用的 mapEmb 引理得到 hΦ、如何表述不同宇宙及如何处理段。简单地把原签名里 Type 改成 Type u，并不能把位于 Type 0 的 Fin 交给固定在 Type u 的参数。

推荐让原域判定 Φ 和固定检查格上的 φ 分别定型，只在长度 n 的同序型输入上要求两者等价。这样没有 universe lifting 的运行时代价，也无须把其他价格域的谓词族一起传给局部定理。对每个 P 使用同一个声明即得全称结论；反过来，全域性质涵盖小格，只需在小格实例化。若验证一组长度上界 N，则分别取 n=0,…,N，枚举每个长度或另证嵌入到同一个较大格。

## 为什么已有的换价引理够用

common_bar_model 把「两张表的全部端点比较相同」等价为「同一张 Fin m 小表分别嵌入两域」，m ≤ 2n。令两表相同即得票面要求的单表分解，包括 n=m=0。证明将第一域出现过的端点排序编号，从序型等价得到第二域的同一个编号；两个回读映射都保持并反射序。对两侧分别应用一次自然性，即得到原表与目标表的真值等价。无需把整个原价格域嵌入固定搜索格，也无需把整个搜索格嵌回原域。这里自然性须为等价，只有单向保持不足以证明两侧等值。

锁定的压缩使用小于该端点的不同价位数，最高秩最多为 2n−1（非空时）。固定 Fin (2*n+1) 有冗余但与受锁输出逐字同型。紧界 Fin (2*n) 也可作为额外优化；m ≤ 2n 的回嵌证书已经体现这一点。对 Fin 1 上的一个点区间，强行要整个 Fin 3 回嵌则为假。SmallModel 结构仅保证长度，归约绑定到 compress 的实际输出。

## 三个主干判定的 hΦ

| 判定 | 在核验中如何使用 hΦ | 结果 |
|:---|:---|:---|
| Chan.Defs.Order.overlapsList? | 空表两侧同假；非空表直接用 Chan.Proofs.InterfaceLaws.mapBarEmb_overlapsList，再经共同小表传递 | overlap_trial 在两个独立宇宙上通过 |
| Chan.Defs.Order.relPos | 四项 [核1,包络1,核2,包络2]，须同时满足各自包含关系，检验 relPos = expansionUp；长度或包含关系不符即假。单独映射四个区间，借 emb_lt_iff 和 le_iff 保留全部分支 | relPos_trial 通过；[A,C,B,C] 为真、[A,A,B,B] 为假，A=[0,1]、B=[2,3]、C=[0,3] |
| Chan.Defs.Center.CanSeedCenter xs i | 固定任意 i。该函数的输入是段，不可直接填入区间表参数；但它只读连续三个 range。先证明将 range 重建成带任意固定标签的段不改判定，再用 mapSeg_seedBounds 和序嵌入传递最大低点与最小高点的比较 | center_trial 从较弱的 ranges 同序型直接证成；center_seg_trial 也从完整段序型证成。越界与三段无交都保留 |

主干 `Chan.Proofs.InterfaceLaws.relPos_mapEmb` 的实参是两个 Center 的 zZone，不是任意四个抽出的核、包络；所以第二行并未假称能直接套该定理。对恰好以两个 zZone 为输入的调用者，该已有引理可直接提供自然性。应用草稿见 Applications.lean，三个判定均未以原草稿中带占位证明的同名结论为依据。

## 段的紧界和有限性

segPrice 读取 range.lo、range.hi、entry、exit 四价，比较任意两个位置的任意两种字段；segShape 逐项保留 dir 和整个 source。仅看 range 会把同一包络内入口、出口相反的两段混为一谈。common_seg_model 给出这个关系与 Seg.mapEmb 共同像的双向等价，且 m ≤ 4n。n=1 已可实现 lo=0、entry=1、exit=2、hi=3，Fin 3 放不下这四级；排成互不相交的 n 组即可达到 4n。n=0 的 Fin 0 留空，代表是空段表。

价格归约本身不约束 Span.first、Span.last；即使只有一段、一个价格，取任意 [j,j] 就已有无限多来源。固定一张方向与来源的具体骨架后，每个位置只有有限个价格四元组。要宣称一整个测试族有限，须选定有限骨架集合（如来源下标另有界），或另证所测谓词忽略／可归约跨度。归约中的谓词须可判定才可执行穷举，传递等价本身不要求 Decidable。

## 适用边界有可执行见证

HasBelow 问「整个价格域里，是否有价格严格低于表中每个低点」。在 Fin 4 的 [[2,2]] 取 0 即真；压缩到 Fin 3 后表为 [[0,0]]，所以为假。严格嵌入 Fin 1 → Fin 4 把 0 送到 2，也能把这个谓词从假变真。Witnesses.lean 用 decide 验证嵌入实例；下方 nonnatural_witness 直接对锁定 compress 用 decide。

## 冻结接口全文

Freeze.lean 已作为独立模块精化；右侧 Fm14Review 名字指向任务目录中经过内核检查的草稿，不是入库路径。推荐保留原 SameOrderType 与 compress_sameOrderType 的签名，其余为补充或替换。三个应用、区间和段归约的 #print axioms 只有 propext、Classical.choice、Quot.sound，无占位证明依赖。

```lean
module
public import Applications
@[expose] public section
namespace Fm14Freeze
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt
universe u v w
variable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]

def SameOrderType {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    (xs : List (Bar S)) (ys : List (Bar T)) : Prop :=
  xs.length = ys.length ∧
    ∀ (i j : Nat) (x x' : Bar S) (y y' : Bar T),
      xs[i]? = some x → xs[j]? = some x' → ys[i]? = some y → ys[j]? = some y' →
        (x.lo ≤ x'.lo ↔ y.lo ≤ y'.lo) ∧ (x.lo ≤ x'.hi ↔ y.lo ≤ y'.hi) ∧
        (x.hi ≤ x'.lo ↔ y.hi ≤ y'.lo) ∧ (x.hi ≤ x'.hi ↔ y.hi ≤ y'.hi)

def BarImage {m : Nat} (cs : List (Bar (Fin m))) (xs : List (Bar P)) : Prop :=
  ∃ f : OrderEmb (Fin m) P, cs.map (mapBarEmb f) = xs

theorem common_bar_model {xs : List (Bar P)} {ys : List (Bar Q)} :
    SameOrderType xs ys ↔
      ∃ m ≤ 2 * xs.length, ∃ cs : List (Bar (Fin m)), BarImage cs xs ∧ BarImage cs ys :=
  Fm14Review.common_bar_model

theorem bar_natural_invariant (Φ : List (Bar P) → Prop) (Ψ : List (Bar Q) → Prop)
    (test : ∀ m, List (Bar (Fin m)) → Prop)
    (hP : ∀ m (cs : List (Bar (Fin m))) (f : OrderEmb (Fin m) P),
      Φ (cs.map (mapBarEmb f)) ↔ test m cs)
    (hQ : ∀ m (cs : List (Bar (Fin m))) (g : OrderEmb (Fin m) Q),
      Ψ (cs.map (mapBarEmb g)) ↔ test m cs)
    {xs : List (Bar P)} {ys : List (Bar Q)} (h : SameOrderType xs ys) :
    Φ xs ↔ Ψ ys :=
  Fm14Review.bar_natural_invariant Φ Ψ test hP hQ h

theorem compress_sameOrderType (bars : List (Bar P)) :
    SameOrderType bars (SmallModel.compress bars).cells :=
  Fm14Review.compress_sameOrderType bars

theorem small_model_reduction {n : Nat}
    (Φ : List (Bar P) → Prop) (φ : List (Bar (Fin (2*n+1))) → Prop)
    (hΦ : ∀ xs ys, xs.length = n → SameOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, ys.length = n → φ ys) :
    ∀ xs, xs.length = n → Φ xs :=
  Fm14Review.small_model_reduction Φ φ hΦ hsmall

def segShape (xs : List (Seg P)) := xs.map fun s => (s.dir, s.source)

def segPrice (s : Seg P) : Fin 4 → P
  | 0 => s.range.lo
  | 1 => s.range.hi
  | 2 => s.entry
  | 3 => s.exit

def SameSegOrderType (xs : List (Seg P)) (ys : List (Seg Q)) : Prop :=
  segShape xs = segShape ys ∧
  ∀ (i j : Nat) (a b : Seg P) (c d : Seg Q), xs[i]? = some a → xs[j]? = some b →
    ys[i]? = some c → ys[j]? = some d → ∀ k l : Fin 4,
    (segPrice a k ≤ segPrice b l ↔ segPrice c k ≤ segPrice d l)

def SegImage {m : Nat} (cs : List (Seg (Fin m))) (xs : List (Seg P)) : Prop :=
  ∃ f : OrderEmb (Fin m) P, cs.map (Seg.mapEmb f) = xs

theorem common_seg_model {xs : List (Seg P)} {ys : List (Seg Q)} :
    SameSegOrderType xs ys ↔ ∃ m ≤ 4 * xs.length, ∃ cs : List (Seg (Fin m)),
      SegImage cs xs ∧ SegImage cs ys :=
  Fm14Review.common_seg_model

theorem seg_model_exists (xs : List (Seg P)) :
    ∃ ys : List (Seg (Fin (4 * xs.length))), SameSegOrderType xs ys :=
  Fm14Review.seg_model_exists xs

theorem seg_model_reduction (shape : List (Dir × Span))
    (Φ : List (Seg P) → Prop) (φ : List (Seg (Fin (4 * shape.length))) → Prop)
    (hΦ : ∀ xs ys, segShape xs = shape → SameSegOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, segShape ys = shape → φ ys) :
    ∀ xs, segShape xs = shape → Φ xs :=
  Fm14Review.seg_model_reduction shape Φ φ hΦ hsmall

abbrev HasBelow (xs : List (Bar P)) : Prop := ∃ p : P, ∀ b ∈ xs, p < b.lo

theorem nonnatural_witness :
    let xs : List (Bar (Fin 4)) := [⟨2, 2, by decide⟩]
    HasBelow xs ∧ ¬HasBelow (SmallModel.compress xs).cells := by decide

end Fm14Freeze
```
