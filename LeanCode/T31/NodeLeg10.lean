module
public import T31.NodeData10
@[expose] public section
namespace T31.Node.Est
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form Node10 CaseGeometry Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def wt24 (d : Data) (n : ℕ) (i : Fin 24) :=
  chargeM d i.val (ends d n).1 (ends d n).2
def legP (x : ℝ) (i : Fin 24) := Zonal.P (i.val+1) (Jet.dot.v x)
def head7 : Finset (Fin 24) := {0,1,2,3,4,5,6}
structure Weights (d : Data) (n : ℕ) (p : Pol) : Prop where
  low : p.M1 = wt24 d n 0 ∧ p.M2 = wt24 d n 1 ∧ p.M3 = wt24 d n 2 ∧
    p.M4 = wt24 d n 3 ∧ p.M5 = wt24 d n 4 ∧ p.M6 = wt24 d n 5 ∧ p.M7 = wt24 d n 6
  sum : p.sum = ∑ i, wt24 d n i
  size : unit p.sum ≤ 999
structure Basis (u : Uni) (y : Fin 24 → ℕ) (x : ℝ) : Prop where
  low : u.p1 = y 0 ∧ u.p2 = y 1 ∧ u.p3 = y 2 ∧ u.p4 = y 3 ∧ u.p5 = y 4 ∧ u.p6 = y 5 ∧ u.p7 = y 6
  poly : ∀ i, Err (y i) (Q*(legP x i+1)) 1
  hr : Err u.hr (Q*(x⁻¹/2)) 1

variable {d : Data} {x : ℝ} {n tl : ℕ} {u : Uni} {p : Pol} {y : Fin 24 → ℕ}

theorem weight_sum (w : Weights d n p) : ∑ i, unit (wt24 d n i) = unit p.sum := by
  simp only [unit,w.sum,Nat.cast_sum,Finset.sum_div]
theorem head_eq (f : Fin 24 → ℝ) :
    ∑ i ∈ head7, f i = f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
  simp only [head7,Finset.sum_insert (by decide : (0:Fin 24) ∉ ({1,2,3,4,5,6} : Finset (Fin 24))),
    Finset.sum_insert (by decide : (1:Fin 24) ∉ ({2,3,4,5,6} : Finset (Fin 24))),
    Finset.sum_insert (by decide : (2:Fin 24) ∉ ({3,4,5,6} : Finset (Fin 24))),
    Finset.sum_insert (by decide : (3:Fin 24) ∉ ({4,5,6} : Finset (Fin 24))),
    Finset.sum_insert (by decide : (4:Fin 24) ∉ ({5,6} : Finset (Fin 24))),
    Finset.sum_insert (by decide : (5:Fin 24) ∉ ({6} : Finset (Fin 24))), Finset.sum_singleton]
  ring

def tailWord (d : Data) (n : ℕ) (y : Fin 24 → ℕ) :=
  ∑ i ∈ univ \ head7, wt24 d n i * y i
theorem leg_eq (w : Weights d n p) (b : Basis u y x) (t : tl = tailWord d n y) :
    leg p tl u = u.hr + unit p.sum * Q - ∑ i, unit (wt24 d n i)*y i := by
  let f (i : Fin 24) := unit (wt24 d n i)*y i
  have H := sum_sdiff (f:=f) (subset_univ head7)
  rw [head_eq] at H
  have T : ∑ i ∈ univ \ head7, f i = unit tl := by
    rw [t]
    simp only [tailWord,f,unit,Nat.cast_sum,Nat.cast_mul,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [T,add_comm] at H
  obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := w.low
  obtain ⟨b1,b2,b3,b4,b5,b6,b7⟩ := b.low
  unfold leg
  rw [a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7]
  exact congrArg (fun z => (u.hr:ℝ) + unit p.sum * Q - z) H

theorem leg_upper (w : Weights d n p) (b : Basis u y x) (t : tl = tailWord d n y) :
    leg p tl u ≤ Q*mainP d n x + 1000 := by
  have lo : ∑ i, (Q * (unit (wt24 d n i)*legP x i) + Q * unit (wt24 d n i) - unit (wt24 d n i))
      ≤ ∑ i, unit (wt24 d n i)*y i := by
    refine sum_le_sum fun i _ => ?_
    have h : 0 ≤ unit (wt24 d n i) := div_nonneg (Nat.cast_nonneg _) scale_pos.le
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (b.poly i).lo h)
  rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,weight_sum w] at lo
  rw [leg_eq w b t]
  change _ ≤ Q*(x⁻¹/2 - ∑ i, unit (wt24 d n i)*legP x i) + 1000
  linarith only [lo,b.hr.hi,w.size]
end
end T31.Node.Est
