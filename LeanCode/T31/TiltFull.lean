module
public import T31.TiltFinish
@[expose] public section
noncomputable section
namespace G16.Red
variable {s : Trial.Program} {c : T31.Axes.Source}
/-- Every address has a new-style proof, including rejected roots. -/
theorem each (h : Full fastLookup point s) (t : s.Certified c)
    {i j k : ℕ} (hi : i<s.g.size) (hj : j<s.g.size) (hk : k<s.g.size) :
    s.stock.Witness c s.f i j k := by
  have pos := Nat.zero_lt_of_lt hj
  have step {a b d n : ℕ} (l : a<b) (e : d<n) : a*n+d < b*n := by
    calc
      _ < a*n+n := Nat.add_lt_add_left e _
      _ = (a+1)*n := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ l
  have u := h ((i*s.g.size+j)*s.g.size+k) (Nat.zero_le _) (by rw [Nat.zero_add]; exact step (step hi hj) hk)
  have div (a : ℕ) {b : ℕ} (z : b<s.g.size) : (a*s.g.size+b)/s.g.size = a := by
    rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt z,Nat.add_zero]
  have md (a : ℕ) {b : ℕ} (z : b<s.g.size) : (a*s.g.size+b)%s.g.size = b := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt z]
  rw [div _ hk,div _ hj,md _ hj,md _ hk] at u
  exact witness lookup_ok points_ok u t
end G16.Red
