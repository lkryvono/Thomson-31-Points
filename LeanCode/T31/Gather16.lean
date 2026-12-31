module
public import T31.Ge16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed CAP
noncomputable section

/-- Failures are indexed by a checked route containing the complete 96-bit row. -/
def gather (n T I R : ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 =>
   let i := field I 16 k
   let bit := if Nat.blt i n && Nat.beq (field T 96 i) (field R 96 k)
     then Nat.shiftLeft 1 (Nat.add 95 (Nat.mul 96 i)) else 1
   Nat.lor bit (gather n T I R k)

theorem one_flag (i : ℕ) : ¬flag i 1 := by
  change ¬ (2^0:ℕ).testBit _ = true
  rw [Nat.testBit_two_pow,decide_eq_true_eq]
  omega

theorem flag_lor {a b i : ℕ} (h : flag i (Nat.lor a b)) : flag i a ∨ flag i b := by
  change (a ||| b).testBit _ = true at h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h

theorem flag_unique {i j : ℕ} (h : flag i (Nat.shiftLeft 1 (Nat.add 95 (Nat.mul 96 j)))) :
    i=j := by
  change (1 <<< (95+96*j) : ℕ).testBit (96*i+95) = true at h
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
  omega

variable {n T I R i m g : ℕ}
theorem gather_sound (h : flag i (gather n T I R m)) :
    ∃ k<m, slot 96 T i = slot 96 R k := by
  induction m with
  | zero => simp [flag,gather] at h
  | succ k ih =>
    rw [gather] at h
    rcases flag_lor h with t|t
    · split at t
      · rename_i e
        have a := flag_unique t
        rw [Bool.and_eq_true,Nat.beq_eq] at e
        exact ⟨k,by omega,by rw [a]; exact e.2⟩
      · exact (one_flag _ t).elim
    · obtain ⟨j,l,b⟩ := ih t
      exact ⟨j,by omega,b⟩

def routeOK (n T g m R I : ℕ) := Nat.beq (Nat.xor (F.high n) g) (gather n T I R m)

theorem route_sound (h : routeOK n T g m R I = true) (hi : i<n) :
    flag i g ∨ ∃ k<m, slot 96 T i = slot 96 R k := by
  by_cases a : flag i g
  · exact Or.inl a
  right
  apply gather_sound (n:=n) (I:=I)
  rw [routeOK,Nat.beq_eq] at h
  rw [← h,flag_miss hi]
  exact a

end
end T31.Lanes
