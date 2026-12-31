module
public import T31.Key4
public import T31.Trilinear

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert
noncomputable section

def Valued (p : TP) (header : ℕ) (k : ℕ) (x : ℝ) :=
  ∃ r, atN (get 168 p.values r) 40 0 = selectKey header k ∧ x = (↑(get 168 p.values r >>> 104):ℝ)

structure RowPass (p : TP) (w : Wire) (i : ℕ) : Prop where
  claim : ∃ X Y : ℕ → ℝ, (∀ k, k<8 → Valued p (get 168 w.t i) k (X k)) ∧
    Oct (digit w.a i) (digit w.b i) (digit w.c i) X Y ∧ Y 6 + digit w.j i ≤ (p.goal:ℝ)

theorem levels_sound {p : TP} {w : Wire} (ok : levels p w = true) {i : ℕ}
    (hi : i<w.n) (a : live w i = true) : RowPass p w i := by
  obtain ⟨z,t⟩ := Bool.and_eq_true_iff.mp ok
  have g : p.goal < 2^64 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp z).1)
  simp only [bind_eq] at t
  have es : Nat.sub (ones4 w.n) (Nat.land (ones4 w.n) (Nat.lor w.exc (Nat.shiftRight w.t 72))) = signal w :=
    signal_def w
  rw [es] at t
  simp only [Bool.and_eq_true] at t
  obtain ⟨⟨⟨⟨_,j⟩,s⟩,r⟩,e⟩ := t
  have sizedJ : Sized w.n 56 w.j := sized_test (by decide) (Nat.eq_of_beq_eq_true j)
  have sizedV : Sized (7*w.n) 64 w.v := sized_test (by decide) (Nat.eq_of_beq_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp r).1).1).1).1).1).1).1).1)
  have ax : checkAxis (ones4 w.n) (traffic w) w (fan p w) = true := r
  have qu := axis_result ax i hi
  have cost := act_cost (sized_part sizedV (k:=6) (by decide)) sizedJ g
    (m:=signal w) (Nat.eq_of_beq_eq_true e) hi (live_bit hi a)
  refine ⟨_,_,?_,qu,cost⟩
  intro k hk
  have y := forall_ok s k hk
  obtain ⟨r0,hr,er⟩ := fan_slot (p:=p) hi a hk (Nat.eq_of_beq_eq_true y)
  exact ⟨r0,hr,congrArg (fun x : ℕ => (x:ℝ)) er⟩

end
end T31.One.Lane
