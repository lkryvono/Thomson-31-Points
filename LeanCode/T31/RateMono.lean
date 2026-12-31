module
public import T31.RadialBank

@[expose] public section
set_option maxHeartbeats 1500000
namespace T31.Rims
open Face Two Outer
theorem node_of_nonnegative {x : ℤ} {p : Poly} (h : 0 ≤ ev p (dec x)) : node x p = true := by
  have q := (Kron.expand_ok [x] [scaleZ] p 0).1
  simp only [Kron.val,zero_mul,add_zero] at q
  have z : 0 ≤ ev (hom [x] [scaleZ] p).1 ((0:ℤ):ℝ) := by
    rw [hom_fst [x] [scaleZ] p _ (y:=dec x) (by norm_num [scaleZ,dec,P16.S];ring)]
    norm_num [scaleZ]
    exact h
  have h0 : 0 ≤ Kron.val 0 (hom [x] [scaleZ] p).1 := by rw [Kron.val_eq] at z; exact_mod_cast z
  rw [q] at h0
  exact decide_eq_true h0

theorem node_down {x m n : ℤ} {p : RP}
    (h : node x (p.below m) = true) (le : n ≤ m) : node x (p.below n) = true := by
  apply node_of_nonnegative
  have g : (n:ℝ) ≤ p.atR (dec x) := le_trans (Int.cast_le.mpr le) (RP.below_ok (node_ok h))
  simp only [RP.below,ev_sub,ev_cons,ev_nil,Int.cast_mul,Int.cast_natCast,mul_zero,add_zero]
  exact sub_nonneg.mpr ((le_div_iff₀ p.posR).mp g)
end T31.Rims

namespace T31.Axes
open Rims Outer Face Words Speed
noncomputable section
/-- The rim uses the maximum over available opposite vertices. -/
theorem Register.relax {r : Register} {T : Outer.Table} {L : Radius}
    (h : r.valid T L = true) {a : Tag} {w k y : ℕ} (u : a.band = r.shelf.band)
    (v : a.poly ∈ r.shelf.polys) (line : a.intercept w k = true)
    {m : ℤ} (pay : (a.poly,m) ∈ r.dues) (le : a.tax-2*amount y ≤ m) :
    a.tick T L r.shelf.point w k y r.shelf.side = true := by
  simp only [Register.valid,Bool.and_eq_true] at h
  have t := List.all_eq_true.mp h.2 _ pay
  exact r.shelf.tick T L h.1.1.2 h.1.2 _ u v
    ((Bool.and_eq_true _ _).mpr ⟨line,node_down t le⟩)

def Line.fits (l : Line) (W : ℕ) (main : Bool) :=
  l.valid &&
    (Nat.ble Speed.C (at64 W 0) && Nat.ble Speed.C (at64 W 1) && Nat.ble Speed.C (at64 W 2)) &&
    decide (excess l.coeff W ≤ if main then get W 2 else 0)

def lineOf (a : Tag) (w k : ℕ) : Line := ⟨w,k,a.coeff,a.degree,a.cost⟩
theorem legal {a b c : Tag} {w j k u v d e : ℕ}
    (i : (lineOf a j k).fits w true = true)
    (p : (lineOf b u v).fits w false = true)
    (q : (lineOf c d e).fits w false = true) : allowed a b c w = true := by
  simp only [Line.fits,lineOf,Bool.and_eq_true,decide_eq_true_eq,ite_true,Bool.false_eq_true,ite_false] at i p q
  unfold allowed
  exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
    ⟨(Bool.and_eq_true _ _).mpr i.1.2.1,i.1.2.2⟩,decide_eq_true (by linarith only [i.2,p.2,q.2])⟩
end
end T31.Axes

-- The local theorem audit includes private lemmas.
