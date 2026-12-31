module
public import T31.Part16
public import T31.ArcAngle

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix
open Speed
open Face (Branch Jet Δ Δ_rot Δ_swap)
noncomputable section

def Root (d u : ℕ) (g : ℝ) :=
  0 < g ∧ 0 < d ∧ w d ≤ Real.sqrt g ∧ Real.sqrt g ≤ w (u+1)
variable {d u : ℕ} {a b c : Side} {r s t : ℝ}

theorem Root.bac {x y z : ℝ} (h : Root d u (Δ x y z)) : Root d u (Δ y x z) := by
  rw [Δ_swap, Δ_rot]; exact h
theorem Root.cab {x y z : ℝ} (h : Root d u (Δ x y z)) : Root d u (Δ z x y) := by
  rw [← Δ_rot]; exact h

def acode (a b c : Side) (d u n : ℕ) :=
  let z := dot a b c
  z.ok && Nat.ble n (Speed.angle z.i.h d u)

theorem angle_le {n : ℕ} (x : Good a r) (y : Good b s) (z : Good c t)
    (hy : (Jet.dot.v s)^2 < 1) (hz : (Jet.dot.v t)^2 < 1)
    (g : Root d u (Δ (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t)))
    (o : acode a b c d u n = true) :
    (n:ℝ) ≤ Face.P16.S * CaseGeometry.angle (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t) := by
  simp only [acode,Bool.and_eq_true,Nat.ble_eq] at o
  have hh := (x.dot y z o.1).2
  obtain ⟨hg,pd,lo,hi⟩ := g
  unfold v at hh
  unfold w at lo hi
  rw [← castS] at hh lo hi
  rw [Nat.cast_add,Nat.cast_one] at hi
  have e := One.speed_angle hy hz hg hh pd lo hi
  rw [castS,div_le_iff₀ pos,mul_comm] at e
  exact le_trans (by exact_mod_cast o.2) e

def fcode (n l m : ℕ) :=
  let a := corner n
  let b := corner l
  let c := corner m
  (part n a b c).sum ((part l b a c).sum (part m c a b))

variable {i j k : Branch} {n l m : ℕ}
theorem Node.fcode (x : Node n i r) (y : Node l j s) (z : Node m k t) :
    Low (Fix.fcode n l m) (i.raw r s t + j.raw s t r + k.raw t r s) := by
  have f := (x.part y z).add ((y.part x z).add (z.part x y))
  rw [← add_assoc, show j.raw s r t = j.raw s t r by unfold Branch.raw; ring] at f
  exact f

def checkV (n l m V : ℕ) :=
  let a := corner n
  let b := corner l
  let c := corner m
  let g := gram a b c
  let d := at64 V 0
  let u := at64 V 1
  let f := fcode n l m
  (g.ok && roots g.i d u && Nat.blt 0 d) &&
  (f.ok && Nat.ble (at64 V 2) f.code) &&
  (acode a b c d u (at64 V 3) && acode b a c d u (at64 V 4) && acode c a b d u (at64 V 5))

def amt (n : ℕ) : ℝ := (n:ℝ)-C
def vertex (V X Y Z : ℕ) : Face.P16.Vertex :=
  ⟨amt (at64 V 2),amt X,amt Y,amt Z,at64 V 3,at64 V 4,at64 V 5⟩

theorem amt_le {a : ℝ} (h : v n ≤ a) : amt n ≤ Face.P16.S*a := by
  rw [amt,← v_cast,mul_comm]
  exact mul_le_mul_of_nonneg_left h pos.le

theorem vx_sound {V X Y Z : ℕ}
    (x : Node n i r) (y : Node l j s) (z : Node m k t)
    (hx : (Jet.dot.v r)^2 < 1) (hy : (Jet.dot.v s)^2 < 1) (hz : (Jet.dot.v t)^2 < 1)
    (a : amt X ≤ Face.P16.S*i.tr.v r)
    (b : amt Y ≤ Face.P16.S*j.tr.v s)
    (c : amt Z ≤ Face.P16.S*k.tr.v t)
    (ok : checkV n l m V = true) :
    (vertex V X Y Z).Correct i j k r s t := by
  simp only [checkV,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨e,g⟩,h⟩,p,q⟩,⟨ab,ba⟩,ca⟩ := ok
  have E := roots_sound (x.good.gram y.good z.good) e g
  have G : Root (at64 V 0) (at64 V 1) (Δ (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t)) :=
    ⟨E.1,h,E.2⟩
  have f := amt_le ((mono q).trans (x.fcode y z p))
  refine ⟨f,a,b,c,angle_le x.good y.good z.good hy hz G ab,?_,
    angle_le z.good x.good y.good hx hy G.cab ca⟩
  rw [Face.angle_swap]
  exact angle_le y.good x.good z.good hx hz G.bac ba

end
end T31.Fix
