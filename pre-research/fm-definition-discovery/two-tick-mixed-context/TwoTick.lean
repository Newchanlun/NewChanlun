import Mathlib.Tactic

namespace TwoTick

structure Tape where
  x : ℚ
  y : ℚ
  hx : 0 < x
  hy : 0 < y

structure W where
  val : ℚ
  pos : 0 < val

def mix (u v : W) (a b : Tape) : Tape :=
  ⟨u.val*a.x+v.val*b.x, u.val*a.y+v.val*b.y,
   add_pos (mul_pos u.pos a.hx) (mul_pos v.pos b.hx),
   add_pos (mul_pos u.pos a.hy) (mul_pos v.pos b.hy)⟩
def rel (a b : Tape) : Tape :=
  ⟨a.x/b.x,a.y/b.y,div_pos a.hx b.hx,div_pos a.hy b.hy⟩
def d (a : Tape) := a.y-a.x
def g (a : Tape) := a.y/a.x
def up (a : Tape) := a.x<a.y

private theorem ext {a b : Tape} (x : a.x = b.x) (y : a.y = b.y) : a=b := by
  cases a; cases b; congr

/-- 同一槽位，可任意嵌套同步正权成分合成与两个方向的比价。 -/
inductive Ctx
  | hole
  | basket (u v : W) (other : Tape) (c : Ctx)
  | numerator (other : Tape) (c : Ctx)
  | denominator (other : Tape) (c : Ctx)
def run : Ctx → Tape → Tape
  | .hole,h => h
  | .basket u v s c,h => mix u v (run c h) s
  | .numerator s c,h => rel (run c h) s
  | .denominator s c,h => rel s (run c h)
def onlyC : Ctx → Prop
  | .hole => True
  | .basket _ _ _ c => onlyC c
  | _ => False
def onlyR : Ctx → Prop
  | .hole => True
  | .basket _ _ _ _ => False
  | .numerator _ c | .denominator _ c => onlyR c

private theorem dmix (u v : W) (a b : Tape) : d (mix u v a b)=u.val*d a + v.val*d b := by
  unfold d mix; dsimp; ring
private theorem grel (a b : Tape) : g (rel a b)=g a/g b := by
  unfold g rel; dsimp; ring
theorem separate_axes (a b : Tape) (hd : d a=d b) (hg : g a=g b) (c : Ctx) :
    (onlyC c → d (run c a)=d (run c b)) ∧
    (onlyR c → g (run c a)=g (run c b)) := by
  induction c with
  | hole => exact ⟨fun _ => hd,fun _ => hg⟩
  | basket u v s c ih => exact ⟨fun h => by simp only [run,dmix,ih.1 h],False.elim⟩
  | numerator s c ih => exact ⟨False.elim,fun h => by simp only [run,grel,ih.2 h]⟩
  | denominator s c ih => exact ⟨False.elim,fun h => by simp only [run,grel,ih.2 h]⟩

/-- 公共基准必须同一条；分配律在原价层逐拍成立。 -/
theorem common_benchmark (u v : W) (a b k : Tape) :
    rel (mix u v a b) k = mix u v (rel a k) (rel b k) := by
  apply ext <;> dsimp [mix,rel] <;> ring

def half : W := ⟨1/2,by norm_num⟩
def bench (t : W) : Tape := ⟨1,t.val,by decide,t.pos⟩
def one : W := ⟨1,by decide⟩
def three : W := ⟨3,by decide⟩
def quote (h : Tape) (b : W) := (h.y+b.val)/(h.x+1)
def probe (b t : W) : Ctx := .numerator (bench t) (.basket half half (bench b) .hole)

theorem read_probe (h : Tape) (b t : W) : up (run (probe b t) h) ↔ t.val < quote h b := by
  have hx := h.hx
  dsimp [probe,run,mix,half,bench,rel,up,quote]
  rw [div_one,lt_div_iff₀ t.pos,lt_div_iff₀ (by linarith : 0<h.x+1)]
  constructor <;> intro k <;> linarith

private theorem threshold (p q : ℚ) (hp : 0<p) (hq : 0<q)
    (z : ∀ t : W, (t.val<p ↔ t.val<q)) : p=q := by
  rcases lt_trichotomy p q with h|h|h
  · exact False.elim ((lt_irrefl p) ((z ⟨p,hp⟩).2 h))
  · exact h
  · exact False.elim ((lt_irrefl q) ((z ⟨q,hq⟩).1 h))

theorem identify (a b : Tape)
    (tests : ∀ s ∈ [one,three], ∀ t, up (run (probe s t) a) ↔ up (run (probe s t) b)) : a=b := by
  have eqp (s : W) (hs : s ∈ [one,three]) : quote a s=quote b s := by
    have pos (h : Tape) : 0<quote h s := div_pos (add_pos h.hy s.pos) (add_pos h.hx zero_lt_one)
    apply threshold _ _ (pos a) (pos b)
    exact fun t => (read_probe a s t).symm.trans ((tests s hs t).trans (read_probe b s t))
  have h₁ := eqp one (by simp)
  have h₃ := eqp three (by simp)
  have ha := a.hx
  have hb := b.hx
  dsimp [quote,one,three] at h₁ h₃
  have h := (div_eq_div_iff (by linarith : a.x+1 ≠ 0) (by linarith : b.x+1 ≠ 0)).mp h₁
  have h' := (div_eq_div_iff (by linarith : a.x+1 ≠ 0) (by linarith : b.x+1 ≠ 0)).mp h₃
  have hx : a.x = b.x := by linarith [show (a.y+3)*(b.x+1)-(a.y+1)*(b.x+1)=2*(b.x+1) by ring,
                                       show (b.y+3)*(a.x+1)-(b.y+1)*(a.x+1)=2*(a.x+1) by ring]
  apply ext hx
  rw [hx] at h₁
  field_simp [ne_of_gt (show 0 < b.x+1 by linarith)] at h₁
  linarith

theorem mixed_iff (a b : Tape) : (∀ c, up (run c a) ↔ up (run c b)) ↔ a=b :=
  ⟨fun h => identify a b (fun s _ t => h (probe s t)), fun e _ => by rw [e]⟩

def flat3 : Tape := ⟨3,3,by decide,by decide⟩
def cutoff : W := ⟨7/4,by norm_num⟩
theorem flats : d (bench one) = d flat3 ∧ g (bench one)=g flat3 ∧
    up (run (probe three cutoff) (bench one)) ∧ ¬up (run (probe three cutoff) flat3) := by
  norm_num [d,g,up,run,probe,one,three,cutoff,half,mix,rel,bench,flat3]

/-- 只固定一个兄弟 (1,s) 而只变基准的方向探针总有盲点。 -/
theorem one_probe_insufficient (s : W) :
    ∃ a b, a≠b ∧ ∀ t, (up (run (probe s t) a) ↔ up (run (probe s t) b)) := by
  let a := bench s
  let b : Tape := ⟨2,2*s.val,by norm_num,mul_pos (by norm_num) s.pos⟩
  refine ⟨a,b,?_,?_⟩
  · intro h
    have e := congrArg Tape.x h
    norm_num [a,b,bench] at e
  · intro t
    rw [read_probe,read_probe]
    have e : quote a s=quote b s := by
      dsimp [a,b,bench,quote]
      ring
    rw [e]

def negSibling (a : Tape) : Tape := ⟨a.y,a.x,a.hy,a.hx⟩

private theorem up_shift (a b : Tape) :
    up (mix half half a (negSibling b)) ↔ d b < d a := by
  dsimp [up,mix,half,negSibling,d]
  constructor <;> intro h <;> linarith
private theorem up_bench (a : Tape) (t : W) : up (rel a (bench t)) ↔ t.val<g a := by
  dsimp [up,rel,bench,g]
  rw [div_one,lt_div_iff₀ t.pos,lt_div_iff₀ a.hx,mul_comm]
private theorem up_d (a : Tape) : up a ↔ 0<d a := by
  exact (sub_pos).symm
private theorem up_g (a : Tape) : up a ↔ 1<g a := by
  simp [up,g,lt_div_iff₀ a.hx]

/-- 各自闭合，但不许交错的两族程序，其行为等价恰为 (末价−首价，末价/首价) 相同。 -/
theorem pure_iff (a b : Tape) :
    (∀ c, onlyC c ∨ onlyR c → (up (run c a) ↔ up (run c b))) ↔ d a=d b ∧ g a=g b := by
  constructor
  · intro H
    constructor
    · have test (z : Tape) : d z<d a ↔ d z<d b :=
        (up_shift a z).symm.trans ((H (.basket half half (negSibling z) .hole)
          (Or.inl trivial)).trans (up_shift b z))
      apply le_antisymm
      · exact le_of_not_gt (fun h => (lt_irrefl (d b)) ((test b).1 h))
      · exact le_of_not_gt (fun h => (lt_irrefl (d a)) ((test a).2 h))
    · apply threshold _ _ (div_pos a.hy a.hx) (div_pos b.hy b.hx)
      intro t
      exact (up_bench a t).symm.trans ((H (.numerator (bench t) .hole) (Or.inr trivial)).trans (up_bench b t))
  · rintro ⟨hd,hg⟩ c (hc|hr)
    · rw [up_d,up_d,(separate_axes a b hd hg c).1 hc]
    · rw [up_g,up_g,(separate_axes a b hd hg c).2 hr]

#print axioms pure_iff
#print axioms one_probe_insufficient
#print axioms separate_axes
#print axioms common_benchmark
#print axioms mixed_iff
#print axioms flats
end TwoTick
