module
public import T31.Ge16
public import T31.Certificates.Lookup.Lookup16
public import T31.Strip

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CAP Lanes
noncomputable section

def Short (n x : ℕ) := x < 2^(96*n)
def Small (n x : ℕ) := Short n x ∧ ∀ j<n, G.get x j < 2^47

theorem ones_eq (n : ℕ) : G.ones n = packSum 96 n (fun _ => 1) := ones96 n
theorem scalar (n c : ℕ) : G.ones n * c = packSum 96 n (fun _ => c) := times_ones n c
theorem scalar' (n c : ℕ) : c * G.ones n = packSum 96 n (fun _ => c) := by
  rw [mul_comm,scalar]
theorem rep {n x : ℕ} (h : Short n x) : x = packSum 96 n (G.get x) :=
  (packSum_slot 96 n x h).symm
theorem small_of {n x : ℕ} (h : G.narrow n x = true) : Small n x := by
  rw [G.narrow,Nat.beq_eq] at h
  have e : x &&& (G.ones n * CAP.mask 47) = x := h
  rw [mask_eq,scalar] at e
  have b : 2^47-1 < (2:ℕ)^96 := by decide
  constructor
  · exact e ▸ (Nat.and_le_right.trans_lt (packSum_lt 96 n _ (fun _ _ => b)))
  · intro j hj
    have g := congrArg (fun y => slot 96 y j) e
    rw [slot_and,slot_packSum _ _ _ (fun _ _ => b) _ hj] at g
    exact (show slot 96 x j < 2^47 by rw [← g];exact Nat.and_le_right.trans_lt (by decide))

theorem all_le {n x y : ℕ} {a b : ℕ → ℕ} (hx : x = packSum 96 n a) (hy : y = packSum 96 n b)
    (fa : ∀ i<n, a i < 2^95) (fb : ∀ i<n, b i < 2^95) (g : G.allGE n x y = true)
    (i : ℕ) (hi : i<n) : b i ≤ a i := by
  rw [G.allGE,Nat.beq_eq] at g
  apply (flag_ge hx hy fa fb hi).mp
  change flag i (G.ge n x y)
  rw [g]
  exact flag_high hi

theorem inner (A w m i j : ℕ) (h : j<m) :
    slot w (slot (w*m) A i) j = slot w A (m*i+j) := by
  apply Nat.eq_of_testBit_eq
  intro l
  simp only [slot_bit]
  by_cases e : l<w
  · have z : w*j+l < w*m := by
      have := Nat.mul_le_mul_left w h
      rw [Nat.mul_succ] at this
      omega
    simp [e,z,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  · simp [e]

theorem spread_repeat {n m x : ℕ} (p : 0<m) (h : Short m x) :
    G.replicateRows x m n = packSum 96 (m*n) (fun j => G.get x (j%m)) := by
  have f : G.replicateRows x m n = packSum (96*m) n (fun _ => x) := by
    change x * CAP.ones (96*m) n = _
    rw [CAP.ones_eq _ _ (by omega),packSum_const (96*m) n x]
  have s : ∀ i<n, x < 2^(96*m) := fun _ _ => h
  rw [f,← packSum_slot 96 (m*n) (packSum (96*m) n (fun _ => x)) (by rw [← Nat.mul_assoc]; exact packSum_lt _ _ _ s)]
  apply packSum_congr
  intro j hj
  have t : j/m < n := (Nat.div_lt_iff_lt_mul p).mpr (by rw [mul_comm];exact hj)
  have e := inner (packSum (96*m) n (fun _ => x)) 96 m (j/m) (j%m) (Nat.mod_lt _ p)
  rw [Nat.div_add_mod,slot_packSum _ _ _ s _ t] at e
  exact e.symm
end
end T31.Words
