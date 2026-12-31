module
public import T31.JetAudit

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

set_option maxRecDepth 8192
open Set
variable {x y i : ℕ}

theorem lane56 (a : good12 x = true) : Fits 63 12 (get 64 x) := by
  intro i hi
  have b : mask12*18374686479671623680 = pack 64 12 (fun _ => 18374686479671623680) := by
    change rep 64 12 * _ = _
    rw [rep_mul (by decide : 0<64)]
  have w := Nat.eq_of_beq_eq_true a
  change x &&& (mask12*18374686479671623680) = 0 at w
  have t := congrArg (fun z : ℕ => z.testBit (64*i+63)) w
  rw [b,Nat.testBit_and,Nat.zero_testBit] at t
  have u := get_bit 64 (pack 64 12 (fun _ => 18374686479671623680)) i 63
  rw [get_pack (show Fits 64 12 (fun _ => 18374686479671623680) from fun _ _ => by dsimp;decide) i hi,
    decide_eq_true (by decide : 63<64),Bool.true_and,show Nat.testBit 18374686479671623680 63 = true by decide] at u
  rw [← u,Bool.and_true] at t
  by_contra! h
  have v := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h (get_lt 64 x i)
  rw [get_bit,t,Bool.and_false] at v
  contradiction

theorem within_ok (a : good12 x = true) (b : good12 y = true)
    (u : within x y = true) (p : x<2^768) (q : y<2^768) (hi : i<12) :
    lane y i ≤ lane x i := by
  apply packed_valid (by decide : 63<64) _ _ (lane56 a) (lane56 b) _ hi
  have e : pack 64 12 (fun _ => 2^63) = bit12 := by rw [← rep_mul (by decide : 0<64)];decide
  rw [pack_get (show Tight 64 12 x from p),pack_get (show Tight 64 12 y from q),e,Nat.and_comm]
  exact Nat.eq_of_beq_eq_true u

theorem Caps.raise {d : Data} {dr k : ℕ} {s : ℝ} (m : Caps d dr k y s)
    (h : ∀ i, i<12 → lane y i ≤ lane x i) : Caps d dr k x s := by
  have w (i : ℕ) (u : i<12) : lc y i ≤ lc x i :=
    div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr (h i u)) le_rfl) scale_pos.le
  exact ⟨m.mr.trans (w _ (by decide)),m.C.trans (w _ (by decide)),m.A.trans (w _ (by decide)),
     m.B.trans (w _ (by decide)),m.Z.trans (w _ (by decide)),m.R.trans (w _ (by decide)),
     m.lo.trans (w _ (by decide)),m.hi.trans (w _ (by decide)),m.dl.trans (w _ (by decide)),
     m.dh.trans (w _ (by decide)),m.al.trans (w _ (by decide)),m.bl.trans (w _ (by decide))⟩

end
end T31.One.Lane.Fix
