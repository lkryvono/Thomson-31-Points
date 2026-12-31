module
public import T31.QS16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix
open Speed
open Face (Jet Δ)
open Face.Chord
noncomputable section

def base1 (A B D : Side) :=
  let e := (oneI.a A.t).inv
  oneI.s ((((B.t.a D.t).pp ((oneI.a A.t).a A.u)).pp e).pp e)
def corr1 (A B D : Side) :=
  let d := ((oneI.a A.t).s B.t).s D.t
  (d.m (dot A B D)).neg
def corr2 (B D : Side) :=
  ((oneI.s B.t).pp (oneI.s D.t)).sq.quart

variable {A B D : Side} {G : J} {r s t : ℝ}

theorem Good.base1 (a : Good A r) (y : Good B s) (z : Good D t) :
    Mem (Fix.base1 A B D) (p1 r (Jet.dot.v s) (Jet.dot.v t)) := by
  have e := (one_mem.add a.prod).inv
  rw [p1,div_eq_mul_inv,← inv_pow,pow_two (1+Jet.dot.v r)⁻¹,← mul_assoc]
  exact one_mem.s ((((y.prod.add z.prod).pp ((one_mem.add a.prod).add a.len)).pp e).pp e)
theorem Good.corr1 (a : Good A r) (y : Good B s) (z : Good D t) :
    Mem (Fix.corr1 A B D) (da r (Jet.dot.v s) (Jet.dot.v t)) := by
  rw [da,neg_mul]
  exact ((((one_mem.add a.prod).s y.prod).s z.prod).mul (a.dot y z)).neg
theorem Good.corr2 (y : Good B s) (z : Good D t) :
    Mem (Fix.corr2 B D) (daSq (Jet.dot.v s) (Jet.dot.v t)) :=
  ((one_mem.s y.prod).pp (one_mem.s z.prod)).sq.quart

def extra (A : Side) (G : J) (n : ℕ) :=
  (((A.u.pp (exactI n)).pp (oneI.a A.t).inv).pp G).top.clip
def Mark.enable (p : Mark) (f : Bool) := mk p.code (f && p.ok)
def corr (A B D : Side) (G : J) : Mark :=
  let m := ((corr1 A B D).top.inf (corr2 B D).top).clip
  (base1 A B D).top.add ((extra A G m.code).enable m.ok)

theorem Good.extra (a : Good A r) {g : ℝ} (hg : Mem G g⁻¹) (n : ℕ) :
    High (Fix.extra A G n) (r^2 * v n / (1 + Jet.dot.v r) / g) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact (((a.len.pp (exact_mem _)).pp (one_mem.add a.prod).inv).pp hg).top.clip

theorem bound_clip (p q : Mark) :
    v (p.inf q).clip.code = max 0 (min (v p.code) (v q.code)) := by
  simp only [Mark.inf,Mark.clip,Mark.cut,vx,vn,bias]

theorem High.when_enabled {a b : ℝ} {x y : Mark} {f : Bool}
    (h : High (x.add y) b) (k : f = true → a ≤ b) :
    High (x.add (y.enable f)) a := by
  intro o
  simp only [Mark.add,Mark.enable,Bool.and_eq_true] at o ⊢
  simp only [High,Mark.add,Bool.and_eq_true] at h
  exact (k o.2.1).trans (h ⟨o.1,o.2.2⟩)

theorem corrected (a : Good A r) (y : Good B s) (z : Good D t)
    (g : Mem G (Δ (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t))⁻¹)
    (pr : 0 < r) (hz : (Jet.dot.v r)^2 < 1)
    (pg : 0 < Δ (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t)) :
    High (corr A B D G) (qs r (Jet.dot.v s) (Jet.dot.v t)) := by
  let m := ((corr1 A B D).top.inf (corr2 B D).top).clip
  have e := a.extra g m.code
  dsimp only [m] at e
  rw [bound_clip] at e
  have f := (a.base1 y z).top.add e
  apply f.when_enabled (f:=m.ok)
  intro o
  simp only [m,Mark.clip,Mark.cut,Mark.inf,Bool.and_eq_true] at o
  exact qs_upper pr hz pg ((a.corr1 y z).top o.1) ((y.corr2 z).top o.2)

end
end T31.Fix
