module
public import T31.Key16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed CAP
noncomputable section

theorem asc_ok {a : ℕ → ℕ} {n i : ℕ} (h : asc n (packSum 96 n a) = true)
    (low : ∀ i<n, a i < 2^94) (hi : i+1<n) : a i < a (i+1) := by
  let k := packSum 96 n a
  let next := k >>> 96
  let old := k &&& CAP.mask (96*(n-1))
  have small : ∀ j<n, a j < 2^96 := fun j u => (low j u).trans (by decide)
  have nx : next = packSum 96 (n-1) (fun j => a (j+1)) := by
    unfold next k
    rw [Nat.shiftRight_eq_div_pow]
    exact packSum_div 96 1 n a (by omega) (fun j u => small j (by omega))
  have prev : old + F.ones (n-1) = packSum 96 (n-1) (fun j => a j+1) := by
    unfold old k
    rw [mask_eq,Nat.and_two_pow_sub_one_eq_mod,packSum_mod _ _ _ _ (by omega)
      (fun j e => small j (by omega)),ones96,packSum_add]
  have z : F.ge (n-1) next (old+F.ones (n-1)) = F.high (n-1) := by
    rw [asc,Nat.beq_eq] at h
    exact h
  have nxlt : ∀ j<n-1, a (j+1) < 2^95 := fun j e => (low _ (by omega)).trans (by decide)
  have prevlt : ∀ j<n-1, a j+1 < 2^95 := fun j e => (Nat.succ_le_of_lt (low j (by omega))).trans_lt (by decide)
  have m : i<n-1 := by omega
  exact (flag_ge nx prev nxlt prevlt m).mp (by rw [z]; exact flag_high m)

variable {f : Bool} {T n i j k : ℕ}
theorem key_small (z : keys f n T = true) (i : ℕ) (hi : i<n) : key f (row T i) < 2^94 := by
  have a := lab_lt z hi (by decide : 0<3)
  have b := lab_lt z hi (by decide : 1<3)
  have c := lab_lt z hi (by decide : 2<3)
  have d := count_le f
  unfold key lex
  omega

def rankRow (f : Bool) (x : ℕ) := indexOf (count f) (lab f x 0) (lab f x 1) (lab f x 2)
def size (f : Bool) := if f then 8436 else 64824
theorem size_eq (f : Bool) : size f = tet (count f) := by
  cases f
  · exact triple_count.1.symm
  · exact triple_count.2.symm

theorem key_rank (z : keys f (size f) T = true) (hi : i<size f) :
    rankRow f (row T i) = i := by
  have h := z
  simp only [keys,Bool.and_eq_true,key_eq] at h
  refine squeeze (a:=fun j => rankRow f (row T j)) ?_ ?_ i hi
  · intro l hl
    have e := index_lt (ordered z hl)
    rw [← size_eq] at e
    exact e
  · intro l hl
    exact index_strict (count_le f) (ordered z (by omega : l < size f)) (ordered z hl)
      (asc_ok h.2 (key_small z) hl)

def readRow (f : Bool) (T i j k : ℕ) := row T (indexOf (count f) i j k)
theorem key_all (z : keys f (size f) T = true) (p : Ordered (count f) i j k) :
    indexOf (count f) i j k < size f ∧
    lab f (readRow f T i j k) 0 = i ∧ lab f (readRow f T i j k) 1 = j ∧
    lab f (readRow f T i j k) 2 = k := by
  have h := index_lt p
  rw [← size_eq] at h
  exact ⟨h,ordered_unique (count_le f) (ordered z h) p (key_rank z h)⟩
end
end T31.Lanes
