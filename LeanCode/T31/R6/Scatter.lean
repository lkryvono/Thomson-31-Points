module
public import T31.R6.Lanes

@[expose] public section
namespace T31.Wide
open CAP
set_option maxHeartbeats 800000
abbrev Word := ℕ → ℕ
abbrev Local := Word → ℕ

def idx (u : Word) : ℕ → ℕ
  | 0 => 0
  | d+1 => u d * 5^d + idx u d
def set (v : Word) (d k : ℕ) : Word := fun i => if Nat.beq i d then k else v i
def grow (f : Local) (need : List ℕ) : ℕ → Word → ℕ
  | 0, v => f v
  | d+1, v =>
    let g k := grow f need d (set v d k)
    if need.contains d then five (5^d) (g 0) (g 1) (g 2) (g 3) (g 4)
    else let x := grow f need d v; five (5^d) x x x x x
def scatter (d : ℕ) (need : List ℕ) (f : Local) := grow f need d (fun _ => 0)

def Reads (need : List ℕ) (f : Local) :=
  ∀ x y, (∀ t ∈ need, x t = y t) → f x = f y
def Alphabet (u : Word) := ∀ t, u t < 5
variable {d n s : ℕ} {u : Word} {f : Local} {need : List ℕ}

theorem idx_lt (h : Alphabet u) (d : ℕ) : idx u d < 5^d := by
  induction d with
  | zero => simp [idx]
  | succ d ih =>
    rw [idx,pow_succ']
    have a := Nat.mul_le_mul_right (5^d) (h d)
    rw [Nat.succ_mul] at a
    omega

theorem grow_room (h : ∀ x, f x ≤ s) (hs : s < 2^wd) (d : ℕ) (v : Word) :
    Room (5^d) (grow f need d v) s := by
  induction d generalizing v with
  | zero =>
    simp only [grow,pow_zero]
    have b := lt_of_le_of_lt (h v) hs
    refine ⟨by simpa using b,fun i hi => ?_⟩
    rw [show i=0 by omega,slot_zero_of_lt wd _ b];exact h v
  | succ d ih =>
    rw [pow_succ',grow]
    dsimp only
    split <;> exact five_room (ih _) (ih _) (ih _) (ih _) (ih _)

theorem grow_ok (h : ∀ x, f x ≤ s) (hs : s < 2^wd) (rd : Reads need f)
    (hu : Alphabet u) (d : ℕ) (v : Word) (hv : ∀ t ∈ need, d ≤ t → v t = u t) :
    slot wd (grow f need d v) (idx u d) = f u := by
  induction d generalizing v with
  | zero =>
    rw [grow,idx,slot_zero_of_lt _ _ (lt_of_le_of_lt (h v) hs)]
    exact rd v u (fun t m => hv t m (Nat.zero_le _))
  | succ d ih =>
    have H := grow_room (need:=need) h hs d
    rw [grow,idx]
    dsimp only
    split
    · rw [five_slot (H _) (H _) (H _) (H _) (idx_lt hu d) (hu d)]
      have spec : ∀ k, u d = k →
          slot wd (grow f need d (set v d k)) (idx u d) = f u := by
        intro k e
        apply ih
        intro t ht b
        by_cases r : t = d
        · subst t;simp [set,e]
        simp [set,r,hv t ht (by omega)]
      split_ifs with a b c e
      · exact spec 0 a
      · exact spec 1 b
      · exact spec 2 c
      · exact spec 3 e
      · have := hu d;exact spec 4 (by omega)
    · rename_i hn
      have nd : d ∉ need := by simpa using hn
      rw [five_slot (H _) (H _) (H _) (H _) (idx_lt hu d) (hu d)]
      simp only [ite_self]
      apply ih
      intro t ht lt
      have ne : t ≠ d := fun q => nd (q ▸ ht)
      exact hv t ht (by omega)

theorem scatter_ok (h : ∀ x, f x ≤ s) (hs : s < 2^wd) (rd : Reads need f)
    (hu : Alphabet u) (hn : ∀ t ∈ need, t<d) :
    Room (5^d) (scatter d need f) s ∧ slot wd (scatter d need f) (idx u d) = f u :=
  ⟨grow_room h hs _ _,grow_ok h hs rd hu _ _ (fun t ht e => (not_lt.mpr e (hn t ht)).elim)⟩
end T31.Wide
