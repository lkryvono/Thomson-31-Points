module
public import T31.Locator
@[expose] public section
namespace T31.Labels.Shelf
noncomputable section
/-- Zero-based addresses in the frozen file. Successful reads are certified
against precisely the same code list as the label proof. -/
def lookup (b : Book) (i : Nat) := (b.read (i/100))[i%100]?
def nameAt (b : Book) (i : Nat) := (lookup b i).getD 0
def Covers (b : Book) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → lookup b i = some (nameAt b i)
theorem rangeSingle (w : List Nat) (k n lo hi : Nat) (size : w.length = n)
    (a : lo = k*100) (z : hi = k*100+n) (u : n≤100) :
    Covers (single w) lo hi := by
  intro i l r
  have h : i % 100 < w.length := by omega
  unfold nameAt lookup
  change w[i%100]? = some (w[i%100]?.getD 0)
  rw [List.getElem?_eq_getElem h]
  rfl
theorem union {l r : Book} (k m : Nat) {a b : Nat} (eq : m=k*100)
    (x : Covers l a m) (y : Covers r m b) : Covers (combine k l r) a b := by
  intro i u v
  by_cases h : i < m
  · have e : Nat.blt (i/100) k = true := Nat.blt_eq.mpr (by omega)
    have t : lookup (combine k l r) i = lookup l i := by simp only [lookup,combine,e,Bool.cond_true]
    unfold nameAt
    rw [t]
    exact x i u h
  · have e : Nat.blt (i/100) k = false := by
      cases c : Nat.blt (i/100) k
      · rfl
      · have := Nat.blt_eq.mp c
        omega
    have t : lookup (combine k l r) i = lookup r i := by simp only [lookup,combine,e,Bool.cond_false]
    unfold nameAt
    rw [t]
    exact y i (by omega) v
theorem coveredMem {b : Book} {n i : Nat} (s : Sound b) (h : Covers b 0 n)
    (e : i<n) : nameAt b i ∈ b.words :=
  s.1 _ _ (List.mem_of_getElem? (h i (Nat.zero_le _) e))
end
end T31.Labels.Shelf
