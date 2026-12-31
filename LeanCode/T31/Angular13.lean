module
public import T31.Q13

@[expose] public section
set_option maxRecDepth 8192
def T31.Fix.Mark.scale (p : T31.Fix.Mark) (k : ℕ) : T31.Fix.Mark := ⟨Speed.upper k p.code,p.ok⟩
namespace T31.Fix.G13
open Speed
open Face (Branch Jet Δ)
open Face.Chord
noncomputable section

def sup (p q : Mark) : Mark := ⟨mx p.code q.code,p.ok && q.ok⟩
def over (p : Mark) (D : J) := ((exactI p.code).xp D.inv).top.enable p.ok

variable {p q : Mark} {a b : ℝ} {D : J}
theorem hi_sup (h : High p a) (g : High q b) : High (sup p q) (max a b) := by
  intro o
  simp only [sup,Bool.and_eq_true,vx] at o ⊢
  exact max_le_max (h o.1) (g o.2)
theorem hi_apply (f : ℕ → ℕ) {c : ℝ} (h : High p a) (l : ∀ i, a ≤ v i → c ≤ v (f i)) :
    High ⟨f p.code,p.ok⟩ c := fun o => l _ (h o)
theorem hi_prod {k i : ℕ} (h : a ≤ v i) (m : 0 ≤ v k) :
    v k * a ≤ v (upper k i) :=
  (mul_le_mul_of_nonneg_left h m).trans (prod_hi k i)
theorem hi_scale {k : ℕ} (h : High p a) (m : 0 ≤ v k) :
    High (p.scale k) (v k*a) :=
  hi_apply (upper k) h (fun _ l => hi_prod l m)
theorem hi_over (h : High p a) (t : Mem D b) (m : 0 ≤ b) :
    High (over p D) (a / b) := by
  have g := ((exact_mem p.code).xp t.inv).top
  intro o
  rw [div_eq_mul_inv]
  simp only [over,Mark.enable,Bool.and_eq_true] at o ⊢
  exact (mul_le_mul_of_nonneg_right (h o.1) (inv_nonneg.mpr m)).trans (g o.2)

def weighted (a b c : Fix.Side) (G D : J) (W : ℕ) :=
  let f := hi a b c G.inv
  let X := (own a f).mag
  let Y := (other a b c f).mag
  let Z := (other a c b f).mag
  let Q := (summed a b c f).top
  let m := (Q.scale (at64 W 0)).add (((X.add (Y.add Z)).scale (at64 W 1)).add
    ((sup X (sup Y Z)).scale (at64 W 2)))
  over m D

abbrev Shift (i j k : Branch) (W : ℕ) :=
  Face.P13.Shift i j k (v (at64 W 0)) (v (at64 W 1)) (v (at64 W 2))

variable {i j k : Branch} {W : ℕ} {r s t : ℝ} {A B E : Fix.Side} {G : J}

theorem weighted_hi (a : Good A r) (y : Good B s) (z : Good E t)
    (u : Shift i j k W) (pr : 0<r) (hz : (Jet.dot.v r)^2 < 1)
    (pg : 0 < Δ (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t))
    (g : Mem G (Δ (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t)))
    (d : Mem D (Den r (Jet.dot.v s) (Jet.dot.v t))) :
    High (weighted A B E G D W) ((Branch.angular i j k (Jet.dot.v s) (Jet.dot.v t)).dd r) := by
  have f := a.hi y z g.inv
  have x := (a.own f).mag
  have l := (mem_other a y z f).mag
  have q := (mem_summed a y z f pr hz).top
  rw [← h_swap] at f
  have e := (mem_other a z y f).mag
  have a1 := hi_scale q u.mid
  have a2 := hi_scale (x.add (l.add e)) u.dev
  have a3 := hi_scale (hi_sup x (hi_sup l e)) u.extra
  exact (hi_over (a1.add (a2.add a3)) d (Real.sqrt_nonneg _)).mono
    (u.angular pr hz pg le_rfl le_rfl le_rfl)
end
end T31.Fix.G13
