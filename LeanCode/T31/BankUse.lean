module
public import T31.Certificates.Bank.Bank4
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
variable {n j k : ℕ} {x y : Row} {d : Data} {a b c : SideBox} {D g : I}
theorem sameAt.fields (t : sameAt x y k n = true) (j : ℕ) (u : j<n) :
    x (k+j) = y (k+j) := Nat.eq_of_beq_eq_true (forall_ok t j u)
theorem sameAt.jump (t : sameAt x y k 12 = true) (l h s : ℕ) (cs tj tk D : I) :
    checkJump x k l h s cs tj tk D = checkJump y k l h s cs tj tk D := by
  have u := sameAt.fields t
  simp only [checkJump,oneE4,enc4,env4,Nat.add_assoc,Nat.reduceAdd,
    show x k=y k from u 0 (by decide),u 1 (by decide),u 2 (by decide),u 3 (by decide),u 4 (by decide),u 5 (by decide),u 6 (by decide),u 7 (by decide),u 8 (by decide),u 9 (by decide),u 10 (by decide),u 11 (by decide)]
theorem sameAxis.knots (t : sameAxis d a x y = true)
    (u : checkKnots d y a b c D = true) : checkKnots d x a b c D = true := by
  apply all_ok
  intro j hj
  rw [bind_eq]
  have F := unbind (forall_ok u j hj)
  have J := unbind (forall_ok (Bool.and_eq_true_iff.mp t).2 j hj)
  simp only [Bool.or_eq_true] at J F ⊢
  rcases J with e|e
  · exact Or.inl e
  change sameAt x y (41+12*j) 12 = true at e
  rw [sameAt.jump e]
  exact F
theorem sameAxis.first (t : sameAxis d a x y = true) :
    ∀ j, j<41 → x j=y j := by
  intro j hj
  simpa only [zero_add] using sameAt.fields (Bool.and_eq_true_iff.mp t).1 j hj
theorem sameAxis.row (t : sameAxis d a x y = true)
    (H : goodRow d a b c g D y = true) : goodRow d a b c g D x = true := by
  have u := sameAxis.first t
  have v := sameAxis.knots t (Bool.and_eq_true_iff.mp H).2
  simp only [goodRow,angleCost,checkAngles,oneE4,enc4,env4,part4,Nat.reduceAdd] at H ⊢
  simp only [v,Bool.and_true,u 1 (by decide),u 2 (by decide),u 3 (by decide),u 4 (by decide),u 5 (by decide),u 6 (by decide),u 7 (by decide),u 8 (by decide),u 9 (by decide),u 10 (by decide),u 11 (by decide),u 12 (by decide),u 13 (by decide),u 14 (by decide),u 15 (by decide),u 16 (by decide),u 17 (by decide),u 18 (by decide),u 19 (by decide),u 20 (by decide),u 21 (by decide),u 22 (by decide),u 23 (by decide),u 24 (by decide),u 25 (by decide),u 26 (by decide),u 27 (by decide),u 28 (by decide),u 29 (by decide),u 30 (by decide),u 31 (by decide),u 32 (by decide),u 33 (by decide),u 34 (by decide),u 35 (by decide),u 36 (by decide),u 37 (by decide),u 38 (by decide),u 39 (by decide),u 40 (by decide)]
  exact (Bool.and_eq_true_iff.mp H).1

end
end T31.One.Lane.Fix
