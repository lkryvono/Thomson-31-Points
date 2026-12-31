module
public import T31.NodeTuned10
@[expose] public section
namespace T31.Node.Est
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form Node10 CaseGeometry Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {d : Data} {x y k n l e : ℕ}

theorem shift_cap (h : x < 65536) : Cap10 (packedShift x) 210 := by
  change (x*18014398509481984 + 16384)*2000000000000000000000000000000000 < 2^210
  omega
theorem e_cap (h : SpanOK d k l) : Cap10 (eWord d k l) 140 := by
  have t : ticks d k + 512 ≤ 106230000512 := by
    have := h.hi
    unfold ticks
    omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left t 2)
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le 58 (2*l)))) (by decide)
theorem lane_cap (w i : ℕ) : Node10.lane w i < 2^64 :=
  Nat.mod_lt _ (by decide : 0 < 2^64)

theorem feeS_cap (h : Cap10 e 140) (w : ℕ) :
    Cap10 (feeS (Node10.lane w 1 + Node10.lane w 5 - jU) e) 224 := by
  have a := lane_cap w 1
  have b := lane_cap w 5
  have c : Node10.lane w 1 + Node10.lane w 5 - jU - jU < 2^65 := by omega
  exact lt_trans (Nat.mul_lt_mul_of_lt_of_lt c (show e < 2^140 from h)) (by decide)
theorem feeU_cap (h : Cap10 e 140) (w i : ℕ) : Cap10 (feeU (Node10.lane w i) e) 224 := by
  have c := lt_of_le_of_lt (Nat.sub_le _ jU) (lane_cap w i)
  have f := Nat.mul_lt_mul_of_lt_of_lt c (show e < 2^140 from h)
  change ((Node10.lane w i - jU) * e)/200000000000 + 1 < 2^224
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.div_le_self _ _) _) (by omega)
theorem feeW_cap (h : Cap10 e 140) (w : ℕ) : Cap10 (feeW (Node10.lane w 0) e) 224 := by
  have c := lt_of_le_of_lt (Nat.sub_le _ jU) (lane_cap w 0)
  have f := Nat.mul_lt_mul_of_lt_of_lt c (show e < 2^140 from h)
  change ((Node10.lane w 0 - jU) * e)/10000000000000000000000 + 1 < 2^224
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.div_le_self _ _) _) (by omega)
theorem at_cap {b : ℕ} (h : b ≤ 64) (s i : ℕ) : Cap10 (atN s b i) 64 :=
  (at_lt _ _ _).trans_le (Nat.pow_le_pow_right (by decide) h)
theorem charge_cap (d : Data) (n : ℕ) (i : Fin 24) : Cap10 (wt24 d n i) 64 :=
  (charge_lt d n i).trans_le (by decide)
theorem sum_cap (d : Data) (n x y : ℕ) : Cap10 (readP d n x y).sum 64 :=
  lt_of_le_of_lt (psize d n x y) (by decide)

end
end T31.Node.Est
