module
public import Mathlib.Order.Monotone.Basic
public import T31.Header16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
noncomputable section

def tri : ℕ → ℕ
 | 0 => 0
 | k+1 => tri k + k + 1
def tet : ℕ → ℕ
 | 0 => 0
 | k+1 => tet k + tri (k+1)
def rank (d i j k : ℕ) := tet (d-1-i) + (tri (d-1-j)+(d-1-k))
def indexOf (d i j k : ℕ) := tet d - 1 - rank d i j k
def lex (i j k : ℕ) := 16384*i + 128*j + k
def Ordered (d i j k : ℕ) := i ≤ j ∧ j ≤ k ∧ k < d

theorem tri_succ (x : ℕ) : tri (x+1) = tri x + x + 1 := rfl
theorem tri_mono : Monotone tri := monotone_nat_of_le_succ (by intro n; rw [tri]; omega)
theorem tet_mono : Monotone tet := monotone_nat_of_le_succ (by intro n; rw [tet]; omega)
theorem triple_count : tet 72 = 64824 ∧ tet 36 = 8436 := by decide +kernel

theorem rank_lo {d i j k : ℕ} : tet (d-1-i) ≤ rank d i j k := Nat.le_add_right ..
theorem rank_hi {d i j k : ℕ} (h : Ordered d i j k) : rank d i j k < tet (d-1-i+1) := by
  obtain ⟨_,_,_⟩ := h
  have a := tri_mono (show d-1-j+1 ≤ d-1-i+1 by omega)
  rw [tri_succ (d-1-j)] at a
  rw [tet,rank]
  omega
theorem rank_lt {d i j k : ℕ} (h : Ordered d i j k) : rank d i j k < tet d :=
  (rank_hi h).trans_le (tet_mono (by unfold Ordered at h;omega))
theorem index_lt {d i j k : ℕ} (h : Ordered d i j k) : indexOf d i j k < tet d := by
  have := rank_lt h
  unfold indexOf
  omega

theorem rank_flip {d i j k a b c : ℕ} (hd : d≤128) (h : Ordered d i j k)
    (g : Ordered d a b c) (l : lex i j k < lex a b c) :
    rank d a b c < rank d i j k := by
  have p := h
  have q := g
  unfold Ordered at p q
  unfold lex at l
  rcases lt_trichotomy i a with ij|rfl|ij
  · exact (rank_hi g).trans_le ((tet_mono (show d-1-a+1 ≤ d-1-i by omega)).trans rank_lo)
  · unfold rank
    by_cases r : j < b
    · have e := tri_mono (show d-1-b+1 ≤ d-1-j by omega)
      rw [tri_succ (d-1-b)] at e
      omega
    · have : j = b := by omega
      subst b; omega
  · omega

theorem index_strict {d i j k a b c : ℕ} (hd : d≤128) (h : Ordered d i j k)
    (g : Ordered d a b c) (l : lex i j k < lex a b c) :
    indexOf d i j k < indexOf d a b c := by
  have := rank_flip hd h g l
  have := rank_lt h
  unfold indexOf
  omega

theorem ordered_unique {d i j k a b c : ℕ} (hd : d≤128) (h : Ordered d i j k)
    (g : Ordered d a b c) (l : indexOf d i j k = indexOf d a b c) :
    i=a ∧ j=b ∧ k=c := by
  rcases lt_trichotomy (lex i j k) (lex a b c) with e|e|e
  · exact ((index_strict hd h g e).ne l).elim
  · unfold Ordered at h g; unfold lex at e; omega
  · exact ((index_strict hd g h e).ne l.symm).elim

theorem squeeze {n : ℕ} {a : ℕ → ℕ} (h : ∀ i<n, a i<n)
    (g : ∀ i, i+1<n → a i < a (i+1)) (i : ℕ) (hi : i<n) : a i = i := by
  have l : ∀ j<n, j ≤ a j := by
    intro j
    induction j with
    | zero => intro;omega
    | succ j ih => intro e; have := g j e; have := ih (by omega); omega
  have u : ∀ j, i+j<n → a i+j ≤ a (i+j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (g (i+j) e))
  have := l i hi
  have := u (n-1-i) (by omega)
  have := h (i+(n-1-i)) (by omega)
  omega
end
end T31.Lanes
