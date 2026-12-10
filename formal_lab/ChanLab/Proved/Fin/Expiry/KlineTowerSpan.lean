module
public import ChanLab.Proved.Base.KlineExpiryBounds
public import Chan.Proofs.CanonicalTowerExistence

/-!
# 到期风险的完整单元跨度：从实际 K 线基底到合法塔各层（#2634 T-O5(a)）

行 k 构成升层后的段 d=k+1；未升层的基底为 d=0。先由 MinThree 推出每个已存在块
在原始底段号中相隔至少 3^d，再由 KlineExpiryBounds 的连续底段定理转为原始 K 线
极值下标步长。在实际升层对象上，合并 source 取跨度的并包，所以相同乘法界也适用于真实段字段。
这是完整单元的必要下界，不是每层都可达到的最短值，更不是从任意持仓前缀起算的剩余时间。
-/
public section
namespace ChanLab.Fin.KlineSpan
open Chan.Defs.Order Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level
open Chan.Proofs.CanonicalTower ChanLab.Base

universe u
variable {P : Type u} [LinearOrder P]

/-- 相邻两个值均至少增加 q。坐标可以是本层段号或底段号。 -/
@[expose] def Gaps (q : Nat) (xs : List Nat) : Prop :=
  ∀ (i : Nat) (h : i+1 < xs.length), xs[i]'(by omega) + q ≤ xs[i+1]

private theorem summed {q : Nat} {xs : List Nat} (h : Gaps q xs)
    (i d : Nat) (hb : i+d < xs.length) :
    xs[i]'(by omega) + q*d ≤ xs[i+d] := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h₀ := ih (by omega)
    have h₁ := h (i+d) (by omega)
    simpa [Nat.mul_succ,Nat.add_assoc] using (Nat.add_le_add_right h₀ q).trans h₁

private theorem localThree {r : BlockRule.{u}} (hm : MinThree r) (k : Nat)
    (s : Stage P) (lc : List Nat) (valid : okV r ((s,lc),k) = true) : Gaps 3 lc := by
  intro i h
  have hi : i < ((lc.zip lc.tail).zipIdx).length := by simp; omega
  have hit := List.all_eq_true.mp valid _ (List.getElem_mem hi)
  simp only [List.getElem_zipIdx,List.getElem_zip,List.getElem_tail,Nat.zero_add] at hit
  obtain ⟨sc, eq⟩ := Option.isSome_iff_exists.mp hit
  exact hm k s.items _ _ _ sc eq

private theorem align {dir : CoarseDirPolicy} {s up : Stage P} {row lc : List Nat}
    (ha : s.ascend dir row = some (lc,up)) :
    up.raw = row ∧ ∀ i ∈ lc, i < s.raw.length := by
  unfold Stage.ascend at ha
  split at ha
  · contradiction
  · rename_i good
    simp at good
    let cuts := row.map (fun j => s.raw.idxOf j)
    change ((cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 dir)).bind
      (fun bs => some (cuts, Stage.mk bs row)) = some (lc, up) at ha
    generalize he : (cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 dir) = v at ha
    cases v with
    | none => contradiction
    | some bs =>
      simp at ha
      obtain ⟨rfl,rfl⟩ := ha
      refine ⟨rfl,?_⟩
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact List.idxOf_lt_length_of_mem (by simpa using good.2 j hj)

private theorem liftGaps {dir : CoarseDirPolicy} {s up : Stage P} {row lc : List Nat}
    (ha : s.ascend dir row = some (lc,up)) {q : Nat} (gap : Gaps q s.raw)
    (three : Gaps 3 lc) : Gaps (q*3) row := by
  have hrow := (ascend_info s row lc up ha).2
  have inRange := (align ha).2
  rw [hrow]
  intro i hi
  simp only [List.length_map] at hi
  have u := three i hi
  have ai := inRange _ (List.getElem_mem (l:=lc) (n:=i) (by omega))
  have bi := inRange _ (List.getElem_mem (l:=lc) (n:=i+1) hi)
  have p := summed gap lc[i] (lc[i+1]-lc[i]) (by omega)
  have idx : lc[i]+(lc[i+1]-lc[i])=lc[i+1] := by omega
  simp only [List.getElem_map,List.getElem?_eq_getElem ai,List.getElem?_eq_getElem bi,Option.getD_some]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left q (show 3 ≤ lc[i+1]-lc[i] by omega)) _).trans (by simpa [idx] using p)

private theorem allRows {r : BlockRule.{u}} (hm : MinThree r) {dir : CoarseDirPolicy}
    {s top : Stage P} {lv : List (Stage P × List Nat)} {rows : List (List Nat)} {k : Nat}
    (hr : realize dir s rows = some (lv,top)) (valid : (lv.zipIdx k).all (okV r) = true)
    (gap : Gaps (3^k) s.raw) (j : Nat) {row : List Nat} (hj : rows[j]?=some row) :
    Gaps (3^(k+j+1)) row := by
  induction rows generalizing s lv k j with
  | nil => simp at hj
  | cons row₀ rows ih =>
    cases ha : s.ascend dir row₀ with
    | none => simp [realize,ha] at hr
    | some pair =>
      obtain ⟨lc,up⟩ := pair
      cases hn : realize dir up rows with
      | none => simp [realize,ha,hn] at hr
      | some pair =>
        obtain ⟨tail,last⟩ := pair
        simp [realize,ha,hn] at hr
        obtain ⟨rfl,rfl⟩ := hr
        simp only [List.zipIdx_cons,List.all_cons,Bool.and_eq_true_iff] at valid
        have lifted := liftGaps ha gap (localThree hm k s lc valid.1)
        cases j with
        | zero => simp at hj; subst row; simpa [Nat.pow_succ] using lifted
        | succ j =>
          have next : Gaps (3^(k+1)) up.raw := by simpa [(align ha).1,Nat.pow_succ] using lifted
          have recu := ih hn valid.2 next j (by simpa using hj)
          simpa [Nat.add_assoc,Nat.add_comm 1 j] using recu

/-- 第 k 个切点行是第 k+1 次升层：其每一完整块至少跨 3^(k+1) 个真实底段。
只需所有块合法，无需规则确定性、默认九段或规范行唯一。 -/
theorem rowSpacing {r : BlockRule.{u}} (hm : MinThree r) {dir : CoarseDirPolicy}
    {b : AltSeq P} (t : LevelTower r dir b) (valid : ValidDecomp t = true)
    (k : Nat) {row : List Nat} (hk : t.cuts[k]? = some row) : Gaps (3^(k+1)) row := by
  unfold ValidDecomp at valid
  cases h : t.stages? with
  | none => simp [h] at valid
  | some lv =>
    obtain ⟨levels,top⟩ := lv
    simp only [h] at valid
    have bot : Gaps (3^0) (Stage.bottom b).raw := by
      intro i hi
      simp [Stage.bottom]
    simpa using allRows hm h valid bot k hk


/-- 用原始 K 线下标而不是层内序号计量：取块覆盖的第一、末条真实底段。
闭区间两端相距至少 steps 个下标，且左右各有一条分型翼。 -/
@[expose] def RawCover (raw : List (Bar P)) (base : AltSeq P) (a b steps : Nat) : Prop :=
  ∃ first last : Seg P,
    base.items[a]? = some first ∧ base.items[b-1]? = some last ∧
    first.source.first + steps ≤ last.source.last ∧
    1 ≤ first.source.first ∧ last.source.last + 1 < raw.length

/-- 合法塔第 k 行相邻原始底段切点 a,b，覆盖 b-a 个底段。先按精确底段数而非级别给下界。 -/
theorem blockSpan {r : BlockRule.{u}} (hm : MinThree r) {dir : CoarseDirPolicy}
    (policy : InitIncludePolicy) (p : PenRule) (start : Nat) (cfg : SegRuleConfig) (raw : List (Bar P))
    (t : LevelTower r dir ((segmentBase policy p start cfg).build raw).seq) (valid : ValidDecomp t = true)
    (k i : Nat) {row : List Nat} (hk : t.cuts[k]? = some row)
    {a b : Nat} (ha : row[i]? = some a) (hb : row[i+1]? = some b) :
    3^(k+1) ≤ b-a ∧ b ≤ ((segmentBase policy p start cfg).build raw).seq.items.length ∧
    RawCover raw ((segmentBase policy p start cfg).build raw).seq a b
      (3 * penRawStep p * (b-a)) := by
  have hj : i+1 < row.length := List.getElem?_eq_some_iff.mp hb |>.1
  have hi : i < row.length := by omega
  have ea : row[i] = a := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans ha)
  have eb : row[i+1] = b := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hb)
  have wid := rowSpacing hm t valid k hk i hj
  rw [ea,eb] at wid
  have pos : 0 < 3^(k+1) := Nat.pow_pos (by decide)
  have ab : a < b := by omega
  have rm : row ∈ t.partition.rows.map CutChain.marks := List.mem_of_getElem? hk
  obtain ⟨chain,_,rfl⟩ := List.mem_map.mp rm
  have bounded := chain.bounded b (List.mem_of_getElem? hb)
  have l := segmentBase_consecutive_span_lower_bound policy p start cfg raw (c:=a) (L:=b-a)
    (by omega) (by omega)
  have e : a+(b-a)-1=b-1 := by omega
  simp only [e] at l
  have fa := (segmentBase_seg_span_lower_bound policy p start cfg raw _ (List.getElem_mem (n:=a) (by omega))).2.1
  have lb := (segmentBase_seg_span_lower_bound policy p start cfg raw _ (List.getElem_mem (n:=b-1) (by omega))).2.2
  exact ⟨by omega,bounded,_,_,List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega),l,fa,lb⟩

/-- 每级每个完整块的通用跨度。k 从第 0 行起算；基底段尚未升层，不能算作该行的块。 -/
theorem layerSpan {r : BlockRule.{u}} (hm : MinThree r) {dir : CoarseDirPolicy}
    (policy : InitIncludePolicy) (p : PenRule) (start : Nat) (cfg : SegRuleConfig) (raw : List (Bar P))
    (t : LevelTower r dir ((segmentBase policy p start cfg).build raw).seq) (valid : ValidDecomp t = true)
    (k i : Nat) {row : List Nat} (hk : t.cuts[k]? = some row)
    {a b : Nat} (ha : row[i]? = some a) (hb : row[i+1]? = some b) :
    RawCover raw ((segmentBase policy p start cfg).build raw).seq a b
      (3 * penRawStep p * 3^(k+1)) ∧ 3 * penRawStep p * 3^(k+1) + 3 ≤ raw.length := by
  obtain ⟨w,_,f,l,ef,el,gap,left,right⟩ := blockSpan hm policy p start cfg raw t valid k i hk ha hb
  have m := Nat.mul_le_mul_left (3 * penRawStep p) w
  refine ⟨⟨f,l,ef,el,?_,left,right⟩,?_⟩ <;> omega

theorem stepConstants : 3 * penRawStep oldPenRule = 12 ∧ 3 * penRawStep newPenRule = 12 ∧
    3 * penRawStep sixBarPenRule = 15 := by decide


/-- 三个正式笔规则：旧、新笔共同步长 12，六根笔步长 15；不是对任意规则指定这两个数。 -/
theorem standardLayerSpan {r : BlockRule.{u}} (hm : MinThree r) {dir : CoarseDirPolicy}
    (policy : InitIncludePolicy) (p : PenRule) (c : Nat)
    (hc : (p = oldPenRule ∧ c = 12) ∨ (p = newPenRule ∧ c = 12) ∨ (p = sixBarPenRule ∧ c = 15))
    (start : Nat) (cfg : SegRuleConfig) (raw : List (Bar P))
    (t : LevelTower r dir ((segmentBase policy p start cfg).build raw).seq) (valid : ValidDecomp t = true)
    (k i : Nat) {row : List Nat} (hk : t.cuts[k]? = some row)
    {a b : Nat} (ha : row[i]? = some a) (hb : row[i+1]? = some b) :
    RawCover raw ((segmentBase policy p start cfg).build raw).seq a b (c*3^(k+1)) ∧
      c*3^(k+1)+3 ≤ raw.length := by
  have e : 3*penRawStep p=c := by
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  simpa only [e] using layerSpan hm policy p start cfg raw t valid k i hk ha hb

private def covers (x y : Span) : Prop := x.first ≤ y.first ∧ y.last ≤ x.last
private theorem coversTrans {x y z : Span} (h : covers x y) (g : covers y z) : covers x z :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩
private theorem foldCovers (xs : List (Seg P)) (a : Span) :
    covers (xs.foldl (fun s (x : Seg P) => s.join x.source) a) a ∧
    ∀ x ∈ xs, covers (xs.foldl (fun s (x : Seg P) => s.join x.source) a) x.source := by
  induction xs generalizing a with
  | nil => exact ⟨⟨le_rfl,le_rfl⟩, by simp⟩
  | cons x xs ih =>
    obtain ⟨h,g⟩ := ih (a.join x.source)
    refine ⟨coversTrans h ⟨Nat.min_le_left ..,Nat.le_max_left ..⟩,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact coversTrans h ⟨Nat.min_le_right ..,Nat.le_max_right ..⟩
    · exact g _ mem

private theorem bracket {xs : List (Seg P)} {a b : Nat} {dir : CoarseDirPolicy} {out : Seg P}
    (hc : BlockRule.coarsen xs a b dir = some out) :
    ∃ (ha : a < xs.length) (hb : b-1 < xs.length), a < b ∧ b ≤ xs.length ∧
      out.source.first ≤ xs[a].source.first ∧ xs[b-1].source.last ≤ out.source.last := by
  unfold BlockRule.coarsen at hc
  split at hc
  · rename_i cond
    obtain ⟨lt,bound⟩ := cond
    cases ex : xs.extract a b with
    | nil => simp [ex] at hc
    | cons x tail =>
      simp [ex] at hc
      subst out
      have all : ∀ z ∈ xs.extract a b, covers (tail.foldl (fun s (e : Seg P) => s.join e.source) x.source) z.source := by
        rw [ex]; intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · exact (foldCovers tail _).1
        · exact (foldCovers tail _).2 _ mem
      have inside (i : Nat) (lo : a≤i) (hi : i<b) :
          xs[i]'(by omega) ∈ xs.extract a b := by
        apply List.mem_of_getElem? (i:=i-a)
        rw [List.extract_eq_take_drop,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
        simp [show a+(i-a)=i by omega]
      exact ⟨by omega,by omega,lt,bound,(all _ (inside a le_rfl lt)).1,(all _ (inside (b-1) (by omega) (by omega))).2⟩
  · contradiction

private theorem pickMap {X Y : Type*} (f : X → Option Y) (xs : List X) (ys : List Y) (m : xs.mapM f = some ys) :
    ∀ (i : Nat) (y : Y), ys[i]? = some y → ∃ x, xs[i]? = some x ∧ f x = some y := by
  induction xs generalizing ys with
  | nil => simp at m; subst ys; simp
  | cons a as ih =>
    cases fa : f a with
    | none => simp [List.mapM_cons,fa] at m
    | some val =>
      cases rest : as.mapM f with
      | none => simp [List.mapM_cons,fa,rest] at m
      | some vs =>
        simp [List.mapM_cons,fa,rest] at m
        subst ys
        intro i y hy
        cases i with
        | zero => simp at hy; subst y; exact ⟨a,rfl,fa⟩
        | succ i => simpa using ih vs rest i y (by simpa using hy)

private theorem blockOfUpper {dir : CoarseDirPolicy} {s up : Stage P} {row lc : List Nat}
    (ha : s.ascend dir row = some (lc,up)) (i : Nat) (seg : Seg P) (hi : up.items[i]? = some seg) :
    ∃ h : i+1 < lc.length, BlockRule.coarsen s.items (lc[i]'(by omega)) lc[i+1] dir = some seg := by
  unfold Stage.ascend at ha
  split at ha
  · contradiction
  · let cuts := row.map (fun j => s.raw.idxOf j)
    change ((cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 dir)).bind
      (fun bs => some (cuts, Stage.mk bs row)) = some (lc, up) at ha
    generalize he : (cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 dir) = v at ha
    cases v with
    | none => contradiction
    | some bs =>
      simp at ha; obtain ⟨rfl,rfl⟩ := ha
      obtain ⟨z,hz,hc⟩ := pickMap _ _ bs he i seg hi
      obtain ⟨h,e⟩ := List.getElem?_eq_some_iff.mp hz
      simp at h; subst z
      exact ⟨by omega,by simpa [List.getElem_zip,List.getElem_tail] using hc⟩

/-- 含 m 个连续段的极值推进下界；起末取真实段对象的 source（并非段编号）。 -/
@[expose] def Spread (q : Nat) (xs : List (Seg P)) : Prop :=
  ∀ i j (hi : i<xs.length) (hj : j<xs.length), i≤j →
    xs[i].source.first + q*(j-i+1) ≤ xs[j].source.last

private theorem liftSpread {dir : CoarseDirPolicy} {s up : Stage P} {row lc : List Nat}
    (ha : s.ascend dir row = some (lc,up)) {q : Nat} (h : Spread q s.items) (three : Gaps 3 lc) :
    Spread (q*3) up.items := by
  intro i j hi hj le
  obtain ⟨hi',ci⟩ := blockOfUpper ha i _ (List.getElem?_eq_getElem hi)
  obtain ⟨hj',cj⟩ := blockOfUpper ha j _ (List.getElem?_eq_getElem hj)
  obtain ⟨boundI,_,_,_,first,_⟩ := bracket ci
  obtain ⟨_,boundJ,_,_,_,last⟩ := bracket cj
  have sum := summed three i (j+1-i) (by omega)
  have sum' : lc[i]'(by omega) + 3*(j+1-i) ≤ lc[j+1] := by
    simpa [show i+(j+1-i)=j+1 by omega] using sum
  have hseg := h _ _ boundI boundJ (by omega)
  have w := Nat.mul_le_mul_left q (show 3*(j-i+1) ≤ lc[j+1]-1-lc[i]+1 by omega)
  rw [Nat.mul_assoc]
  omega

private theorem baseSpread (policy : InitIncludePolicy) (p : PenRule) (start : Nat) (cfg : SegRuleConfig) (raw : List (Bar P)) :
    Spread (3 * penRawStep p) ((segmentBase policy p start cfg).build raw).seq.items := by
  intro i j hi hj le
  have h := segmentBase_consecutive_span_lower_bound policy p start cfg raw (c:=i) (L:=j-i+1) (by omega) (by omega)
  simpa [show i+(j-i+1)-1=j by omega] using h

private theorem everySpread {r : BlockRule.{u}} (hm : MinThree r) {dir : CoarseDirPolicy}
    {s top : Stage P} {lv : List (Stage P × List Nat)} {rows : List (List Nat)} {k q : Nat}
    (hr : realize dir s rows = some (lv,top)) (valid : (lv.zipIdx k).all (okV r) = true)
    (sp : Spread q s.items) :
    (∀ j (z : Stage P × List Nat), lv[j]? = some z → Spread (q*3^j) z.1.items) ∧
    Spread (q*3^rows.length) top.items := by
  induction rows generalizing k q s lv with
  | nil => simp [realize] at hr; obtain ⟨rfl,rfl⟩ := hr; exact ⟨by simp, by simpa using sp⟩
  | cons a rows ih =>
    cases ha : s.ascend dir a with
    | none => simp [realize,ha] at hr
    | some pair =>
      obtain ⟨lc,up⟩ := pair
      cases er : realize dir up rows with
      | none => simp [realize,ha,er] at hr
      | some pair =>
        obtain ⟨l,t⟩ := pair
        simp [realize,ha,er] at hr; obtain ⟨rfl,rfl⟩ := hr
        simp only [List.zipIdx_cons,List.all_cons,Bool.and_eq_true_iff] at valid
        obtain ⟨all,final⟩ := ih er valid.2 (liftSpread ha sp (localThree hm k s lc valid.1))
        refine ⟨?_,by simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 3] using final⟩
        intro j z mem
        cases j with
        | zero => simp at mem; subst z; simpa using sp
        | succ j =>
          simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 3] using all j z (by simpa using mem)

/-- 任一成功还原的连续 d 层前缀，只要每个实际块均合法，其末层段对象的 source
    自身亦有下界；对任意连续 m 个同层段给出 m 倍下界。零次升级就是实际 segmentBase。 -/
theorem stageSourceSpan {r : BlockRule.{u}} (hm : MinThree r) {dir : CoarseDirPolicy}
    (policy : InitIncludePolicy) (p : PenRule) (start : Nat) (cfg : SegRuleConfig) (raw : List (Bar P))
    {rows : List (List Nat)} {lv : List (Stage P × List Nat)} {top : Stage P}
    (hr : realize dir (Stage.bottom ((segmentBase policy p start cfg).build raw).seq) rows = some (lv,top))
    (valid : (lv.zipIdx).all (okV r) = true) :
    Spread (3 * penRawStep p * 3^rows.length) top.items :=
  (everySpread hm hr valid (baseSpread policy p start cfg raw)).2


/-- 从整座合法塔直接读取第 d 个 Stage（底层 d=0）。若 d 为最后一次升级后的顶层，
    读 stages? 的 top 项；其余深度读返回的 levels。两种读法的量纲一致。 -/
theorem towerSourceSpan {r : BlockRule.{u}} (hm : MinThree r) {dir : CoarseDirPolicy}
    (policy : InitIncludePolicy) (p : PenRule) (start : Nat) (cfg : SegRuleConfig) (raw : List (Bar P))
    (t : LevelTower r dir ((segmentBase policy p start cfg).build raw).seq) (valid : ValidDecomp t = true)
    {lv : List (Stage P × List Nat)} {top : Stage P} (hr : t.stages? = some (lv,top)) :
    (∀ d (z : Stage P × List Nat), lv[d]?=some z → Spread (3*penRawStep p*3^d) z.1.items) ∧
    Spread (3*penRawStep p*3^t.cuts.length) top.items := by
  have ok : (lv.zipIdx).all (okV r) = true := by simpa only [ValidDecomp,hr] using valid
  exact everySpread hm hr ok (baseSpread policy p start cfg raw)

end ChanLab.Fin.KlineSpan
