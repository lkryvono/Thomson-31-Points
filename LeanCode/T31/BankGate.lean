module
public import T31.BankUse
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {q : B4.Pack} {n i j w v h : ℕ} {a b c : SideBox} {D : I} {x y z r s t : Row}
    {f : Cert.Face} {e : B4.Extra} {p : SGrid} {g : Account}
theorem cellValid.change (T : cellValid q.r.d a b c D x y z = true)
    (X : sameAxis q.r.d a r x = true) (Y : sameAxis q.r.d b s y = true)
    (Z : sameAxis q.r.d c t z = true) : cellValid q.r.d a b c D r s t = true := by
  simp only [cellValid,Bool.and_eq_true] at T ⊢
  exact ⟨⟨⟨T.1.1.1,sameAxis.row X T.1.1.2⟩,sameAxis.row Y T.1.2⟩,sameAxis.row Z T.2⟩
theorem cross.strips (C : cross q p j w h v = true) (E : basePage q w v = true) :
    stripValid q p j w h = true := by
  obtain ⟨K,G⟩ := Bool.and_eq_true_iff.mp C
  have K0 := Nat.eq_of_beq_eq_true K
  obtain ⟨u,v0,_⟩ := cut136 K0
  have L (i : ℕ) (b : i<3) : atN h 24 i = atN w 24 i := by
    change get 24 h i = get 24 w i
    apply Nat.eq_of_testBit_eq
    intro k
    rw [get_bit,get_bit]
    by_cases t : k<24
    · rw [bit136 K0 (show 24*i+k<136 by omega)]
    simp [t]
  simp only [basePage,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq] at E
  simp only [stripValid,L 0 (by decide), L 1 (by decide), L 2 (by decide),
    ← v0,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq]
  rcases E with o|⟨A,R⟩
  · exact Or.inl o
  refine Or.inr ⟨⟨K0,A⟩,?_⟩
  rcases R with r|⟨⟨⟨r,s⟩,t⟩,P⟩
  · exact Or.inl r
  simp only [Bool.and_eq_true,Bool.or_eq_true] at G
  rcases G with r|⟨⟨X,Y⟩,Z⟩
  · exact Or.inl r
  exact Or.inr ⟨⟨⟨(sameAxis.first X 0 (by decide)).trans r,(sameAxis.first Y 0 (by decide)).trans s⟩,
    (sameAxis.first Z 0 (by decide)).trans t⟩,cellValid.change (q:=q) P X Y Z⟩
theorem debitAll.full (B : every (bankItem q g) n = true) (T : debitAll q g n f e = true) :
    strips q f e = true := by
  apply all_ok
  intro j hj
  have E := unbind (forall_ok T j hj)
  obtain ⟨z,c⟩ := Bool.and_eq_true_iff.mp E
  have t := unbind (unbind (forall_ok B _ (Nat.blt_eq.mp z)))
  rw [readStrip,bind_eq,bind_eq]
  exact cross.strips (unbind (unbind c)) t

end
end T31.One.Lane.Fix
