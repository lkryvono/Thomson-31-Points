module
public import T31.BoxGate16

@[expose] public section
namespace T31.Face.P16
open Speed
set_option maxRecDepth 8192
noncomputable section

/-- Child interval, parent interval, child and parent losses. -/
structure Slice (x X : Interval) (a b : ℕ) : Prop where
  inside : x.pts ⊆ X.pts
  width : (x.b-x.a)^2 * (b:ℝ) ≤ (X.b-X.a)^2 * (a:ℝ)

variable {x y z X Y Z : Interval} {a b : ℕ} {i j k : Branch} {m e K L M : ℝ}

theorem Slice.debit (t : Slice x X a b) (K : ℝ) :
    x.err K * (b:ℝ) ≤ X.err K * (a:ℝ) := by
  have v := mul_le_mul_of_nonneg_left t.width (le_max_left 0 K)
  unfold Interval.err
  linarith only [v]

theorem Axis.restrict (h : Axis i j k X Y Z m e K)
    (sx : Slice x X a b) (sy : Slice y Y a b) (sz : Slice z Z a b) :
    Axis i j k x y z m e K :=
  ⟨fun r hr => h.smooth _ (sx.inside hr),fun r hr s hs t ht =>
    h.bounds _ (sx.inside hr) _ (sy.inside hs) _ (sz.inside ht)⟩

theorem inherited (sx : Slice x X a b) (sy : Slice y Y a b) (sz : Slice z Z a b)
    (hb : 0<b) (h : (X.err K + Y.err L + Z.err M)*S ≤ (b:ℝ)) :
    (x.err K + y.err L + z.err M)*S ≤ (a:ℝ) := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<b by exact_mod_cast hb)
  have f := mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add (sx.debit K) (sy.debit L)) (sz.debit M)) pos.le
  linarith only [f,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg a)]

end
end T31.Face.P16
namespace T31.Lanes
open Speed Face
noncomputable section

def shareLoss (lo hi L H a b : ℕ) :=
  Nat.ble L lo && Nat.ble lo hi && Nat.ble hi H &&
  Nat.ble (Nat.mul (Nat.mul (Nat.sub hi lo) (Nat.sub hi lo)) b)
    (Nat.mul (Nat.mul (Nat.sub H L) (Nat.sub H L)) a)

theorem slice_ok {lo hi L H a b : ℕ} (h : shareLoss lo hi L H a b = true)
    {x X : Interval} (e1 : x.a=Fix.v lo) (e2 : x.b=Fix.v hi)
    (e3 : X.a=Fix.v L) (e4 : X.b=Fix.v H) : P16.Slice x X a b := by
  simp only [shareLoss,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨p,q⟩,s⟩,t⟩ := h
  have o := p.trans (q.trans s)
  constructor
  · rw [Interval.pts,Interval.pts,e1,e2,e3,e4]
    exact Set.Icc_subset_Icc (Fix.mono p) (Fix.mono s)
  · have f : ((hi-lo:ℕ):ℝ)^2 * b ≤ ((H-L:ℕ):ℝ)^2 * a := by
      rw [pow_two,pow_two]
      exact_mod_cast t
    rw [Nat.cast_sub q,Nat.cast_sub o] at f
    rw [e1,e2,e3,e4]
    unfold Fix.v
    have d := div_le_div_of_nonneg_right f (sq_nonneg Fix.sc)
    rw [← sub_div,← sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
      div_pow,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact d

end
end T31.Lanes
