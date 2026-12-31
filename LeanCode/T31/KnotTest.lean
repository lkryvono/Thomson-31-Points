module
public import T31.KnotDelta

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def maxp (x l h : ℚ) := if x≤0 then x*l else x*h
def scoreK (Q : ParamsK ℚ) (w y : ℕ) :=
  let ri := q56 w 0
  let rh := q56 w 1
  let di := q56 w 6
  let dh := q56 w 7
  let X := maxp Q.gain di dh
  decide (Q.offset ≤ q56 y 0) && decide (q56 y 1 ≤ Q.half) && decide (Q.half ≤ q56 y 2) &&
    decide (X+maxp (-Q.x) ri rh ≤ q56 y 3) && decide (X+maxp Q.x ri rh ≤ q56 y 4) &&
    decide (maxp Q.y (ri*di) (rh*dh) ≤ q56 y 5)
def testK (d : Data) (t : Tables) (ep : EP) (i dr k : ℕ) :=
  scoreK (knParams d dr k) (t.mesh ((k+1)*128) >>> 80) (spikeN d ep i k)
def testKs (d : Data) (t : Tables) (ep : EP) (n i : ℕ) :=
  every (testK d t ep i (dir d n i)) (d.k-1-1)

variable {s : ℝ} {w y k n : ℕ} {d : Data} {t : Tables}
theorem maxp_ok (x l h : ℚ) (a : (l:ℝ) ≤ s) (b : s ≤ h) :
    (x:ℝ)*s ≤ ((maxp x l h:ℚ):ℝ) := by
  unfold maxp
  split_ifs with E
  · rw [Rat.cast_mul];exact mul_le_mul_of_nonpos_left a (by exact_mod_cast E)
  rw [Rat.cast_mul];exact mul_le_mul_of_nonneg_left b (by exact_mod_cast le_of_not_ge E)

theorem agreeK (hk : knots d = true) (b : k+1<d.k-1) (n : ℕ) :
    difference (jetForm d n k) (jetForm d n (k+1)) (knot d (k+1)) =
      resultK (knParams d n k) (knot d (k+1)) := by
  have B := KJ.arcQ hk b (rawB d (n/2))
  have W := KJ.arcQ hk b (rawW d d.w (n/2))
  simp only [jetForm,model,knParams]
  cases linked d (n/2)
  · have V := (KJ.same (direct d (n/2)) (knot d (k+1))).sum (B.flip (n.testBit 0))
    have L := W.mul (1/2)
    simp only [Bool.cond_false,bare,difference,resultK]
    have V0 := V.sum (KJ.same (Jet.constant 0) (knot d (k+1)))
    rw [V0.d]
    simp only [Jet.constant,sub_self,Rat.cast_mul,Rat.cast_zero,Rat.cast_neg,zero_mul,add_zero]
    congr 1 <;> linarith only [L.d]
  exact diff_body (direct d (n/2)) (n.testBit 0) B W (KJ.arcQ hk b (rawW d d.A (opp d (n/2))))
      (KJ.arcQ hk b (rawW d d.m (n/2))) (KJ.arcQ hk b (rawT d (n/2) 0))
      (KJ.arcQ hk b (rawT d (n/2) 1)) (KJ.arcQ hk b (rawT d (n/2) 2))

end
end T31.One.Lane.Fix
