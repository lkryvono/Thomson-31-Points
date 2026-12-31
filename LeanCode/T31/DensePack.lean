module
public import T31.Dense32
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 3500000
namespace T31.One.Lane.Dense
open Finset Cert
noncomputable section

def baseR (d : Data) (u i : ℕ) :=
  get 96 Denseq24 i * unit + ∑ l ∈ range 24, get 96 (radDense l) i * rawM d u l
def addR (d : Data) (u v i : ℕ) := baseR d u i + get 96 Denseq25 i * v
def addI (d : Data) (u i : ℕ) := baseR d u i + if i<788 then 2^92 else 0
def askR (d : Data) (u a : ℕ) :=
  4 * unit * (Cert.norm d + sigma (at40 u) 7) + a * unit

theorem pack_sum (w n k : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ l ∈ range k, pack w n (f l)) = pack w n (fun i => ∑ l ∈ range k, f l i) := by
  simp only [pack,mul_sum]
  exact sum_comm

theorem repack {w n v : ℕ} (a : Tight w n v) (k : ℕ) :
    v*k = pack w n (fun i => get w v i * k) := by
  rw [← pack_mul,pack_get a]

theorem basis_exp (d : Data) (u : ℕ) : rowDense u (tailsDense d) = pack 96 4593 (baseR d u) := by
  rw [row_expand,repack small24.1]
  have z : ∑ l ∈ range 24, radDense l * rawM d u l =
      ∑ l ∈ range 24, pack 96 4593 (fun i => get 96 (radDense l) i * rawM d u l) :=
    sum_congr rfl fun l h => repack (rad_small (mem_range.mp h)).1 _
  rw [z,pack_sum,pack_add]
  rfl

theorem extra_exp (d : Data) (u v : ℕ) :
    rowDense u (tailsDense d) + Denseq25*v = pack 96 4593 (addR d u v) := by
  rw [basis_exp,repack small25.1,pack_add]
  rfl

def mark92 := Nat.mod (Nat.shiftLeft onesDense 92) (Nat.shiftLeft 1 (96*788))
theorem pre_eq : mark92 = rep 96 788 * 2^92 := by decide +kernel
theorem padded_exp (d : Data) (u : ℕ) :
    rowDense u (tailsDense d) + mark92 = pack 96 4593 (addI d u) := by
  have t : mark92 = pack 96 4593 (fun i => if i<788 then 2^92 else 0) := by
    rw [pre_eq,rep_mul (by decide : 0<96)]
    unfold pack
    apply Eq.trans _ (sum_subset (show range 788 ⊆ range 4593 from range_mono (by decide))
      (f:=fun i => (2^96)^i * (if i<788 then 2^92 else 0)) (by
        intro i _ h
        rw [if_neg (fun l => h (mem_range.mpr l)),mul_zero]))
    exact sum_congr rfl fun i h => by rw [if_pos (mem_range.mp h)]
  rw [basis_exp,t,pack_add]
  rfl

theorem basic_cost (d : Data) (u : ℕ) (i : ℕ) (hi : i<4593) : baseR d u i ≤ 25*2^80 := by
  have a : ∑ l ∈ range 24, get 96 (radDense l) i * rawM d u l ≤ ∑ _ ∈ range 24, (2:ℕ)^40*2^40 :=
    sum_le_sum fun l hl => Nat.mul_le_mul ((rad_small (mem_range.mp hl)).2 i hi).le (rawM_lt ..).le
  have b := Nat.mul_le_mul (small24.2 i hi).le (by decide : unit ≤ 2^40)
  apply le_trans (Nat.add_le_add b a)
  simp

theorem extra_cost (d : Data) (u : ℕ) {v : ℕ} (hv : v<2^40) :
    Fits 95 4593 (addR d u v) := by
  intro i hi
  unfold addR
  have a := basic_cost d u i hi
  have b := Nat.mul_le_mul (small25.2 i hi).le hv.le
  omega

theorem cost95 (d : Data) (u : ℕ) {a : ℕ} (ha : a<2^40) :
    askR d u a < 2^95 := by
  have t : ∑ l ∈ range 24, rawM d u l ≤ ∑ _ ∈ range 24, (2:ℕ)^40 :=
    sum_le_sum fun l _ => (rawM_lt ..).le
  simp only [sum_const,card_range,smul_eq_mul] at t
  rw [askR,norm_expand]
  unfold unit
  omega

theorem skip_cost (d : Data) (u : ℕ) : Fits 95 4593 (addI d u) := by
  intro i hi
  unfold addI
  have b := basic_cost d u i hi
  split <;> omega
end
end T31.One.Lane.Dense
