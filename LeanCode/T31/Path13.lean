module
public import T31.Paid13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words.Path
open Speed Finset
noncomputable section

def phi (A : ℕ → ℕ) (b tape : ℕ) : ℕ → ℕ
 | 0 => field (A 0) 4608 b
 | n+1 => field tape 4608 n

def check (A : ℕ → ℕ) (b tape : ℕ) : ℕ → Bool
 | 0 => true
 | n+1 => G.step (phi A b tape n) (A (n+1)) (phi A b tape (n+1)) && check A b tape n

def attempt (A : ℕ → ℕ) (n b tape V : ℕ) :=
  if check A b tape n then
    G.finish V (Nat.add (G.spread (phi A b tape n)) (G.column (A (n+1)) b))
  else 0

variable {A : ℕ → ℕ} {n b tape V : ℕ} {x : ℕ → ℕ}

theorem extend (h : check A (x 0) tape n = true) (g : ∀ i≤n, Small 2304 (A i))
    (p : ∀ i≤n+1, x i < 48) :
    Small 48 (phi A (x 0) tape n) ∧
    money (G.get (phi A (x 0) tape n) (x (n+1))) ≤
      ∑ i ∈ range (n+1), price (A i) (x i) (x (i+1)) := by
  induction n with
  | zero =>
    rw [phi,row_get _ _ (p 1 (by decide)),sum_range_one]
    exact ⟨small_row (g 0 le_rfl) (p 0 (by decide)),le_rfl⟩
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    obtain ⟨u,v⟩ := ih h.2 (fun i hi => g i (by omega)) (fun i hi => p i (by omega))
    obtain ⟨w,z⟩ := step u (g _ le_rfl) h.1 (p (n+1) (by omega)) (p _ le_rfl)
    rw [sum_range_succ]
    exact ⟨w,z.trans (add_le_add v le_rfl)⟩

theorem path (h : marked (x (n+1)) (attempt A n (x 0) tape V))
    (g : ∀ i<n+2, Small 2304 (A i)) (p : ∀ i<n+2, x i < 48)
    (e : x (n+2) = x 0) (v : V < 2^47) :
    money V ≤ ∑ i ∈ range (n+2), price (A i) (x i) (x (i+1)) := by
  rw [attempt] at h
  split at h
  · rename_i a
    obtain ⟨u,t⟩ := extend a (fun i hi => g i (by omega)) (fun i hi => p i (by omega))
    have z := close_cost u (g (n+1) (by omega)) (p 0 (by omega)) (p (n+1) (by omega)) v h
    rw [sum_range_succ,e]
    exact z.trans (add_le_add t le_rfl)
  · simp [marked] at h

abbrev Choices := List (ℕ × ℕ)
def options (M : ℕ → ℕ → ℕ) (n b V : ℕ) : Choices → ℕ
 | [] => 0
 | p::ps => Nat.lor (attempt (M p.1) n b p.2 V) (options M n b V ps)

theorem found {M : ℕ → ℕ → ℕ} {ps : Choices} {i : ℕ}
    (h : marked i (options M n b V ps)) :
    ∃ p ∈ ps, marked i (attempt (M p.1) n b p.2 V) := by
  induction ps with
  | nil => simp [options,marked] at h
  | cons p ps ih =>
    rw [options] at h
    change Nat.testBit (_ ||| _) _ = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with z|z
    · exact ⟨p,List.mem_cons_self,z⟩
    · obtain ⟨q,hq,y⟩ := ih z
      exact ⟨q,List.mem_cons_of_mem _ hq,y⟩

def cyclic (M : ℕ → ℕ → ℕ) (n V : ℕ) (opts : ℕ → Choices) :=
  Nat.blt V (2^47) && (List.range 48).all fun b =>
    Nat.beq (options M n b V (opts b)) G.marks

theorem row {M : ℕ → ℕ → ℕ} {opts : ℕ → Choices}
    (h : cyclic M n V opts = true) (p : ∀ i<n+2, x i<48) (e : x (n+2) = x 0)
    (g : ∀ b<48, ∀ t ∈ opts b, ∀ i<n+2, Small 2304 (M t.1 i)) :
    ∃ t ∈ opts (x 0), money V ≤ ∑ i ∈ range (n+2), price (M t.1 i) (x i) (x (i+1)) := by
  simp only [cyclic,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,List.mem_range,Nat.beq_eq] at h
  have b := p 0 (by omega)
  have f := all_marks (p (n+1) (by omega))
  rw [← h.2 _ b] at f
  obtain ⟨t,a,y⟩ := found f
  exact ⟨t,a,path y (g _ b _ a) p e h.1⟩
end
end T31.Words.Path
