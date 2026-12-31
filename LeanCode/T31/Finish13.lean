module
public import T31.Step13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CAP Lanes
noncomputable section

def marked (i x : ℕ) := x.testBit (4608*i+95) = true
theorem marks_eq : G.marks = packSum 4608 48 (fun _ => 2^95) := by
  change G.strideOnes 4608 48 <<< 95 = _
  rw [Nat.shiftLeft_eq,stride _ _ (by decide),mul_comm,← packSum_const]

variable {i b V x A : ℕ}
theorem marked_pack {f : ℕ → ℕ} (h : i<48) (hf : ∀ i<48, f i < 2^96) :
    marked i (packSum 4608 48 f) ↔ 2^95 ≤ f i := by
  have t := slot_bit 4608 (packSum 4608 48 f) i 95
  have up : 2^96 < (2:ℕ)^4608 := Nat.pow_lt_pow_right (by decide) (by decide)
  rw [slot_packSum _ _ _ (fun j hj => (hf j hj).trans up) _ h] at t
  simp only [show (95:ℕ)<4608 by decide,decide_true,Bool.true_and] at t
  rw [marked,← t,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have z := hf i h
  norm_num at z ⊢
  omega
theorem all_marks (h : i<48) : marked i G.marks := by
  rw [marks_eq,marked_pack h (fun _ _ => by decide)]

theorem finish {f : ℕ → ℕ} (hx : x = packSum 4608 48 f)
    (hf : ∀ j<48, f j < 2^95) (hV : V < 2^47) (hi : i<48) (h : marked i (G.finish V x)) :
    G.H + V ≤ f i := by
  have l : ∀ j<48, G.H+V ≤ 2^95 + f j := by intro j _; unfold G.H;omega
  change (G.marks &&& ((G.marks+x)-G.strideOnes 4608 48*(G.H+V))).testBit _ = true at h
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  have e := h.2
  rw [hx,marks_eq,stride _ _ (by decide),mul_comm _ (G.H+V),← packSum_const,
    ← packSum_add,packSum_sub _ _ _ _ l] at e
  have g : ∀ j<48, 2^95 + f j - (G.H+V) < 2^96 := fun j hj => by have := hf j hj;omega
  have d := (marked_pack hi g).mp e
  omega

theorem finish_zero (hV : V < 2^47) (hi : i<48) : ¬marked i (G.finish V 0) := by
  intro o
  have h : (0:ℕ) = packSum 4608 48 (fun _ => 0) := by rw [packSum_const _ _ 0,zero_mul]
  have e := finish h (fun _ _ => by decide) hV hi o
  unfold G.H at e
  omega

theorem column_eq (A : ℕ) (hb : b<48) :
    G.column A b = packSum 4608 48 (fun i => mat A i b) := by
  refine (extract (m:=48) (n:=48) A (b*96) (by omega)).trans ?_
  apply packSum_congr
  intro j _
  apply Nat.eq_of_testBit_eq
  intro k
  change (slot 96 (A >>> (b*96)) (48*j)).testBit k = (slot 96 A (48*j+b)).testBit k
  simp only [slot_bit,Nat.testBit_shiftRight]
  congr 2
  omega
end
end T31.Words
