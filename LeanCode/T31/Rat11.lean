module
public import T31.NodeHop10
public import T31.Dcompute
@[expose] public section
noncomputable section
namespace T31.Node.Red
open T31.One Lane Lane.Fix Cert T31.Face Est Record
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
def Universal11 (d : Data) (geo : ℕ → ℕ → ℕ → Node10.Tree3) : Prop :=
  ∀ i j k : ℕ, i ≤ j → j ≤ k → k < 3 → Checked3 (GeoSpec10 d) ⟨0,i,j,k⟩ (geo i j k)
def D : ℕ := 100000000000
def q : ℕ := 1152921504606846976
theorem d_cast : (D:ℝ) = scale := by norm_num [D,scale]
theorem q_cast : (q:ℝ) = Q := by norm_num [q,Q]
def near (y a b : ℕ) :=
  Nat.ble (y*b) (a+b) && Nat.ble a ((y+1)*b)
def nearRad (y a b : ℕ) :=
  Nat.ble ((y-1)*(y-1)*b) (a*a) && Nat.ble (a*a) ((y+1)*(y+1)*b)

variable {a b y r : ℕ} {u z : ℝ}
theorem near_ok (h : near y a b = true) (p : 0 < (b:ℝ)) (e : u*b = a) : Err y u 1 := by
  simp only [near,Bool.and_eq_true,Nat.ble_eq] at h
  have l := Nat.cast_le (α:=ℝ) |>.mpr h.1
  have k := Nat.cast_le (α:=ℝ) |>.mpr h.2
  push_cast at l k
  apply abs_le.mpr
  constructor <;> apply (mul_le_mul_iff_left₀ p).mp <;> linarith only [e,l,k]
theorem rad_ok (h : nearRad y a b = true) (p : 0 < z) (v : z*z = b)
    (e : u*z = a) : Err y u 1 := by
  simp only [nearRad,Bool.and_eq_true,Nat.ble_eq] at h
  have l := Nat.cast_le (α:=ℝ) |>.mpr h.1
  have k := Nat.cast_le (α:=ℝ) |>.mpr h.2
  push_cast at l k
  have g : ((y-1:ℕ):ℝ)*z ≤ (a:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← v] at l
    linarith only [l]
  have f : (a:ℝ) ≤ ((y:ℝ)+1)*z := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← v] at k
    linarith only [k]
  have s : (y:ℝ) ≤ ((y-1:ℕ):ℝ)+1 := by exact_mod_cast (show y ≤ y-1+1 by omega)
  apply abs_le.mpr
  constructor <;> apply (mul_le_mul_iff_left₀ p).mp <;>
    linarith only [e,g,f,mul_le_mul_of_nonneg_right s p.le]
def testP (y d p n _ _ : ℕ) :=
  Nat.ble (y*d+q*n) (q*(p+d)+d) && Nat.ble (q*(p+d)) ((y+1)*d+q*n)
theorem poly_ok {i : Fin 24} (hr : r ≤ 2*D)
    (h : Cert.Z.compute D r (i.val+1) (testP y) = true) :
    Err y (Q*(legP (r/scale) i + 1)) 1 := by
  obtain ⟨d,p,n,_,_,hp,hk,eq,_⟩ := T31.One.Z.compute_sound (by decide : 0<D) hr (by omega) h
  simp only [testP,Bool.and_eq_true,Nat.ble_eq] at hk
  have l := Nat.cast_le (α:=ℝ) |>.mpr hk.1
  have k := Nat.cast_le (α:=ℝ) |>.mpr hk.2
  push_cast at l k
  rw [d_cast] at eq
  rw [q_cast] at l k
  change (p:ℝ) - n = d * legP (r/scale) i at eq
  have dp : 0 < (d:ℝ) := by positivity
  apply abs_le.mpr
  constructor <;> apply (mul_le_mul_iff_left₀ dp).mp <;>
    linarith only [l,k,congrArg (fun x => Q*x) eq]
end T31.Node.Red
end
