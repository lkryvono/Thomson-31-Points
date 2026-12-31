module
public import T31.Certificates.Stock.Stock16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Trial.Stock
open Lanes Axes Speed
noncomputable section
variable (s : Stock) (c : Axes.Source) (f : Bool)
def Patch (a n : ℕ) :=
  ∀ r, a ≤ r → r < a+n →
    s.Slab c f ((r/s.g.size)/s.g.size) ((r/s.g.size)%s.g.size) (r%s.g.size)

def demand (d : Tape) (atRow : ℕ → ℕ) (r : ℕ) :=
  s.tagged f d (atRow r) ((r/s.g.size)/s.g.size) ((r/s.g.size)%s.g.size) (r%s.g.size)

theorem private_page {d : Tape} {mask atRow : ℕ → ℕ} {a n : ℕ}
    (h : (s.align f d).Paid c mask)
    (test : All (s.demand f d atRow) a n) : s.Patch c f a n := by
  intro i l u
  exact ⟨d,mask,atRow i,h,test.get i l u⟩

variable {s c f}
theorem Patch.append {a m n : ℕ} (h : s.Patch c f a m) (q : s.Patch c f (a+m) n) :
    s.Patch c f a (m+n) := by
  intro r l u
  by_cases b : r < a+m
  · exact h r l b
  · exact q r (by omega) (by omega)
theorem Patch.slab {a n i j k : ℕ} (h : s.Patch c f a n)
    (hj : j<s.g.size) (hk : k<s.g.size)
    (lo : a ≤ ((i*s.g.size+j)*s.g.size+k)) (up : ((i*s.g.size+j)*s.g.size+k)<a+n) :
    s.Slab c f i j k := by
  have pos := Nat.zero_lt_of_lt hj
  have u := h _ lo up
  have div (a : ℕ) {b : ℕ} (h : b<s.g.size) : (a*s.g.size+b)/s.g.size = a := by
    rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt h,Nat.add_zero]
  have md (a : ℕ) {b : ℕ} (h : b<s.g.size) : (a*s.g.size+b)%s.g.size = b := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt h]
  rw [div _ hk,div _ hj,md _ hj,md _ hk] at u
  exact u
theorem Patch.full
    (hg : s.g.ok = true) (hk : keys f (size f) s.T = true)
    (p : s.Patch c f 0 (s.g.size*s.g.size*s.g.size)) : s.Complete c f := by
  refine ⟨hg,hk,?_⟩
  intro i hi j hj k hu
  have step {a b d n : ℕ} (l : a<b) (e : d<n) : a*n+d < b*n := by
    calc
      _ < a*n+n := Nat.add_lt_add_left e _
      _ = (a+1)*n := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ l
  exact p.slab hj hu (Nat.zero_le _) (by rw [Nat.zero_add];exact step (step hi hj) hu)
end
end T31.Trial.Stock
