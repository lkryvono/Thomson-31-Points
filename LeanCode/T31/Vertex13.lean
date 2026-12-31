module
public import T31.Knot13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix.G13
open Speed
open Face (Branch Jet Δ)
noncomputable section

structure Row where
  f : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

namespace Row
variable (p : Row)

def check (x y z d u l : ℕ) :=
  let a := point x
  let b := point y
  let c := point z
  let g := gram a b c
  let t := val x y z
  (g.ok && roots g.i d u && Nat.blt 0 d) &&
  (t.ok && Nat.ble (Nat.add (Nat.sub C G.H) (Nat.add l p.f)) t.code) &&
  (acode a b c d u p.x && acode b a c d u p.y && acode c a b d u p.z)

def Correct (i j k : Branch) (a b c L : ℝ) :=
  (p.f:ℝ)-G.H + sc*L ≤ sc*(i.raw a b c + j.raw b c a + k.raw c a b) ∧
  (p.x:ℝ) ≤ sc*CaseGeometry.angle (Jet.dot.v a) (Jet.dot.v b) (Jet.dot.v c) ∧
  (p.y:ℝ) ≤ sc*CaseGeometry.angle (Jet.dot.v b) (Jet.dot.v c) (Jet.dot.v a) ∧
  (p.z:ℝ) ≤ sc*CaseGeometry.angle (Jet.dot.v c) (Jet.dot.v a) (Jet.dot.v b)

theorem score {l : ℕ} {a : ℝ} {t : Mark} (k : Low t a)
    (h : t.ok = true)
    (sel : Nat.add (Nat.sub C G.H) (Nat.add l p.f) ≤ t.code) :
    (p.f:ℝ)-G.H + sc*w l ≤ sc*a := by
  have b : ((C-G.H:ℕ):ℝ) + ((l:ℝ)+p.f) ≤ (t.code:ℝ) := by
    exact_mod_cast (show C-G.H + (l+p.f) ≤ t.code from sel)
  rw [Nat.cast_sub (by decide : G.H≤C)] at b
  rw [w,mul_div_cancel₀ _ pos.ne']
  have u := amt_le (k h)
  change (t.code:ℝ)-C ≤ sc*a at u
  linarith only [u,b]

variable {x y z d u l : ℕ} {i j k : Branch} {a b c : ℝ}
theorem sound (xx : Knot x i a) (yy : Knot y j b) (zz : Knot z k c)
    (hx : (Jet.dot.v a)^2 < 1) (hy : (Jet.dot.v b)^2 < 1) (hz : (Jet.dot.v c)^2 < 1)
    (ok : p.check x y z d u l = true) :
    p.Correct i j k a b c (w l) := by
  simp only [check,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨e,g⟩,h⟩,q,r⟩,⟨ab,ba⟩,ca⟩ := ok
  have E := roots_sound (xx.good.gram yy.good zz.good) e g
  have G : Root d u (Δ (Jet.dot.v a) (Jet.dot.v b) (Jet.dot.v c)) := ⟨E.1,h,E.2⟩
  refine ⟨p.score (xx.val yy zz) q r,angle_le xx.good yy.good zz.good hy hz G ab,?_,
    angle_le zz.good xx.good yy.good hx hy G.cab ca⟩
  rw [Face.angle_swap]
  exact angle_le yy.good xx.good zz.good hx hz G.bac ba

def total (i j k : Branch) (a b c : ℝ) :=
  (p.f:ℝ)-G.H + i.w*p.x + j.w*p.y + k.w*p.z +
    sc*(i.tr.v a+j.tr.v b+k.tr.v c)

theorem lower {L m : ℝ} (q : p.Correct i j k a b c L)
    (hi : 0 ≤ i.w) (hj : 0 ≤ j.w) (hk : 0 ≤ k.w)
    (h : sc*m ≤ p.total i j k a b c) :
    m+L ≤ Branch.value i j k a b c := by
  obtain ⟨f,x,y,z⟩ := q
  apply le_of_mul_le_mul_left _ pos
  simp only [Branch.value,Branch.side]
  unfold total at h
  linarith only [f,h,mul_le_mul_of_nonneg_left x hi,mul_le_mul_of_nonneg_left y hj,mul_le_mul_of_nonneg_left z hk]
end Row
end
end T31.Fix.G13
