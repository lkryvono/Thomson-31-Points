module
public import T31.NodeBound10
@[expose] public section
namespace T31.Node.Est
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form Node10 CaseGeometry Finset
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

variable {d : Data} {x y k n : ℕ}

/-- An integer in units 1/64 after adding 128. -/
def centre (s : ℕ) : ℝ := (s:ℝ)/64-128
def packedShift (s : ℕ) :=
  Nat.mul (Nat.add (Nat.mul s 18014398509481984) 16384) 2000000000000000000000000000000000

def readP (d : Data) (n s t : ℕ) : Pol :=
  let v := fun i => chargeM d i (ends d n).1 (ends d n).2
  ⟨wt24 d n 0,wt24 d n 1,wt24 d n 2,wt24 d n 3,wt24 d n 4,wt24 d n 5,wt24 d n 6,sigma v 24,packedShift s,packedShift t⟩

theorem packed_eq (x : ℕ) : Q * centre x + 16384 = shift (packedShift x) := by
  change _ = shift ((x * 18014398509481984 + 16384)*2000000000000000000000000000000000)
  norm_num [shift,Q,centre,scale]
  ring
theorem shifts (d : Data) (n x y : ℕ) : Shifts (readP d n x y) (centre x) (centre y) :=
  ⟨le_of_eq (packed_eq x),le_of_eq (packed_eq y)⟩

theorem at_lt (s i b : ℕ) : atN s b i < 2^b := by
  rw [fetch]
  exact Nat.mod_lt _ (by positivity)
theorem charge_lt (d : Data) (n : ℕ) (i : Fin 24) : wt24 d n i < 2^40 := by
  unfold wt24 chargeM
  split <;> exact at_lt .. 
theorem psum (d : Data) (n x y : ℕ) :
    (readP d n x y).sum = ∑ i, wt24 d n i := by
  simp only [readP,sigma_fin,wt24]
theorem psize (d : Data) (n x y : ℕ) : (readP d n x y).sum ≤ 24*2^40 := by
  rw [psum]
  refine le_trans (sum_le_sum (g:=fun _ => 2^40) (fun i _ => (charge_lt d n i).le)) ?_
  simp
theorem weights (d : Data) (n x y : ℕ) : Weights d n (readP d n x y) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,psum ..,?_⟩
  have h := Nat.cast_le (α:=ℝ) |>.mpr (psize d n x y)
  norm_num only [unit,scale,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at h ⊢
  linarith only [h]

def guardAt (d : Data) (n k : ℕ) : Bool :=
  let v := readK d n k
  Nat.ble v.m0 200000000000 && Nat.ble v.w0 400000000000 &&
  Nat.ble v.x0 1400000000000 && Nat.ble v.y0 1400000000000 && Nat.ble v.z0 1400000000000 &&
  Nat.ble 4403599627370496 v.B0 && Nat.ble v.B0 4603599627370496

private theorem unit_ok {m j : ℕ} (h : j ≤ m*100000000000) : |unit j| ≤ (m:ℝ) := by
  have q := Nat.cast_le (α:=ℝ) |>.mpr h
  have z : 0 ≤ unit j := div_nonneg (Nat.cast_nonneg _) scale_pos.le
  rw [abs_of_nonneg z]
  norm_num [unit,scale] at q ⊢
  linarith only [q]
private theorem bias_ok {j : ℕ} (a : 4403599627370496 ≤ j) (b : j ≤ 4603599627370496) :
    |bias j| ≤ 1000 := by
  have u := Nat.cast_le (α:=ℝ) |>.mpr a
  have v := Nat.cast_le (α:=ℝ) |>.mpr b
  norm_num only [Nat.cast_ofNat] at u v
  norm_num [abs_le,bias,scale]
  constructor <;> linarith only [u,v]

private theorem two {x : ℕ} (p : x ≤ 200000000000) : |unit x| ≤ 2 := by
  simpa only [Nat.cast_ofNat] using unit_ok (m:=2) p
private theorem four {x : ℕ} (p : x ≤ 400000000000) : |unit x| ≤ 4 := by
  simpa only [Nat.cast_ofNat] using unit_ok (m:=4) p
private theorem fourteen {x : ℕ} (p : x ≤ 1400000000000) : |unit x| ≤ 14 := by
  simpa only [Nat.cast_ofNat] using unit_ok (m:=14) p
private theorem twenty (s i : ℕ) : |unit (at40 s i)| ≤ 20 := by
  have p := unit_ok (m:=20) (j:=at40 s i) (le_trans (at_lt s i 40).le (by decide))
  simpa only [Nat.cast_ofNat] using p
theorem coeff_ok (l : guardAt d n k = true) (h : guardAt d n (k+1) = true) :
    Coeff (readK d n k) := by
  simp only [guardAt,Bool.and_eq_true,Nat.ble_eq] at l h
  obtain ⟨⟨⟨⟨⟨⟨m,w⟩,x⟩,y⟩,z⟩,p⟩,q⟩ := l
  obtain ⟨⟨⟨⟨⟨⟨M,W⟩,X⟩,Y⟩,Z⟩,P⟩,Q⟩ := h
  exact ⟨two m,two M,fourteen x,fourteen X,fourteen y,fourteen Y,fourteen z,fourteen Z,
    twenty _ _,twenty _ _,four w,four W,bias_ok p q,bias_ok P Q⟩

end
end T31.Node.Est
