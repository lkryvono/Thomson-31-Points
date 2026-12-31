module
public import T31.DenseOuter
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 3500000
namespace T31.One.Lane.Dense
open Finset Cert CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

def channel (l i : ℕ) := ((get 96 (radDense l) i:ℝ)-4*scale)/scale
def reciprocal (i : ℕ) := (get 96 Denseq24 i:ℝ)/scale
def squared (i : ℕ) := (get 96 Denseq25 i:ℝ)/scale
def charges (d : Data) (n : Pair31) (l : ℕ) :=
  (chargeM d l n.1 n.2:ℝ)/scale
def col (d : Data) (n : Pair31) (m i : ℕ) :=
  reciprocal i + (∑ l ∈ range 24, charges d n l * channel l i) + (m:ℝ)/scale * squared i

theorem col_bound {d : Data} {n : Pair31} {j m i : ℕ} (h : claimR d n j m i) :
    weight40 d d.A (idP n) j ≤ col d n m i := by
  unfold claimR askR addR baseR at h
  rw [norm_expand] at h
  have p := Nat.cast_le (α:=ℝ) |>.mpr h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,rawM_eq,unit_scale,Nat.cast_ofNat] at p
  let A := fun l => (chargeM d l n.1 n.2:ℝ)
  let R := fun l => (get 96 (radDense l) i:ℝ)
  have pay : (∑ l ∈ range 24, charges d n l * channel l i) * scale^2 =
      (∑ l ∈ range 24, R l * A l) - 4*scale*(∑ l ∈ range 24, A l) := by
    rw [sum_mul,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    unfold charges channel R A
    have := scale_pos
    field_simp
  change (lowR d n j:ℝ)/scale ≤ _
  apply le_of_mul_le_mul_right _ (pow_pos scale_pos 2)
  rw [col,add_mul,add_mul,pay]
  unfold reciprocal squared
  have z (x : ℝ) : x/scale * scale^2 = x * scale := by have := scale_pos; field_simp
  have w (x y : ℝ) : x/scale * (y/scale) * scale^2 = y*x := by have := scale_pos; field_simp
  rw [z,z,w]
  unfold R A
  linarith only [p]

def mixR (u a b : ℝ) := (1-u)*a + u*b
def radius (i : ℕ) := (3408+i:ℝ)/4000

/-- A single shared scalar interpolation contract. Its constants and mesh do
    not depend on d, the hull code or the branch of the cover. -/
def SharedRadial :=
  ∀ i : ℕ, i < 4592 → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    let r := mixR u (radius i) (radius (i+1))
    mixR u (reciprocal i) (reciprocal (i+1)) ≤ r⁻¹ ∧
    mixR u (squared i) (squared (i+1)) ≤ r^2 ∧
    ∀ l : ℕ, l < 24 → mixR u (channel l i) (channel l (i+1)) ≤
      -2 * Zonal.P (l+1) (1-r^2/2)

theorem chord_param {r : ℝ} (a : 0.852 ≤ r) (b : r ≤ 2) :
    ∃ i : ℕ, i < 4592 ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
      r = mixR u (radius i) (radius (i+1)) ∧ (1.049 ≤ r → 788 ≤ i) := by
  rcases b.eq_or_lt with e|e
  · exact ⟨4591,by decide,1,by norm_num,le_rfl,by rw [e]; norm_num [mixR,radius],fun _ => by decide⟩
  let v : ℝ := 4000*r-3408
  let i := ⌊v⌋₊
  have nz : 0 ≤ v := by unfold v;linarith
  have lo : (i:ℝ) ≤ v := Nat.floor_le nz
  have hi : v < i+1 := Nat.lt_floor_add_one v
  refine ⟨i,?_,v-i,by linarith,by linarith,?_,?_⟩
  · have g : (i:ℝ)<4592 := by unfold v at lo;linarith
    exact_mod_cast g
  · unfold mixR radius v
    push_cast
    ring
  intro t
  exact Nat.le_floor (by unfold v;push_cast;linarith)

theorem knot_lower {Y : Config} (hy : admissible Y) {d : Data} {n : Pair31} {j m : ℕ}
    (shared : SharedRadial) (domain : (if roleP d n = 1 then 1.049 else 0.852) ≤ chord Y n.1 n.2 ∧ chord Y n.1 n.2 ≤ 2)
    (test : ∀ i : ℕ, i<4593 → (roleP d n=1 → 788 ≤ i) → claimR d n j m i) :
    weight40 d d.A (idP n) j ≤ residual d Y n.1 n.2 + (m:ℝ)/scale * chord Y n.1 n.2 ^ 2 := by
  have lb : 0.852 ≤ chord Y n.1 n.2 := le_trans (by split <;> norm_num) domain.1
  obtain ⟨i,hi,u,hu,hv,eq,key⟩ := chord_param lb domain.2
  have rangeOK (h : roleP d n=1) : 788 ≤ i := key (by simpa only [h,if_true] using domain.1)
  have g := col_bound (test i (by omega) rangeOK)
  have h := col_bound (test (i+1) (by omega) (fun l => Nat.le_succ_of_le (rangeOK l)))
  have a : weight40 d d.A (idP n) j ≤ mixR u (col d n m i) (col d n m (i+1)) := by
    unfold mixR
    linarith only [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr hv),mul_le_mul_of_nonneg_left h hu]
  obtain ⟨r,s,t⟩ := shared i hi u hu hv
  rw [← eq] at r s t
  have z := chord_sq hy.2 n.1 n.2
  rw [show 1-chord Y n.1 n.2^2/2 = ⟪Y n.1,Y n.2⟫ by linarith only [z]] at t
  have q (l : ℕ) (hl : l ∈ range 24) :=
    mul_le_mul_of_nonneg_left (t l (mem_range.mp hl)) (show 0 ≤ charges d n l by unfold charges scale; positivity)
  have pay := sum_le_sum q
  have b := mul_le_mul_of_nonneg_left s (div_nonneg (Nat.cast_nonneg (α:=ℝ) m) scale_pos.le)
  unfold mixR at r b
  have alg (x y z : ℝ) : x * mixR u y z = (1-u)*(x*y)+u*(x*z) := by unfold mixR; ring
  have alg' (x y : ℝ) : x*(-2*y) = -(2*(x*y)) := by ring
  simp only [alg,alg',sum_add_distrib,← mul_sum,sum_neg_distrib] at pay
  unfold col mixR at a
  unfold residual
  change weight40 d d.A (idP n) j ≤ (chord Y n.1 n.2)⁻¹ - (∑ l : Fin 24, 2 * (charges d n l * Zonal.P (l.val+1) ⟪Y n.1,Y n.2⟫)) + (m:ℝ)/scale * chord Y n.1 n.2 ^ 2
  rw [Fin.sum_univ_eq_sum_range (n:=24) (fun l => 2 * (charges d n l * Zonal.P (l+1) ⟪Y n.1,Y n.2⟫))]
  rw [← mul_sum]
  linarith only [a,r,b,pay]
end
end T31.One.Lane.Dense
