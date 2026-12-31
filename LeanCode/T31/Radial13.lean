module
public import T31.Project13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CAP Lanes
noncomputable section

def j (q : ℕ) := G.jOf q - 163
def l (q : ℕ) := G.kOf q - 163
def sides (S q : ℕ) := G.get S (j q) + G.get S (l q)
theorem pair_range {q : ℕ} (h : q<6) : j q < 3 ∧ l q < 3 := by
  have : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases this with h|h|h|h|h|h <;> subst q <;> decide +kernel

theorem six (S : ℕ) : G.six S = packSum 96 6 (fun i => sides S (5-i)) := by
  have e (x y : ℕ) : Nat.add x (Nat.shiftLeft y 96) = x + 2^96*y := by
    change x+(y<<<96)=_
    rw [Nat.shiftLeft_eq,mul_comm]
  rw [packSum_succ,packSum_succ,packSum_succ,packSum_succ,packSum_succ,packSum_succ,packSum_zero,mul_zero,add_zero]
  unfold G.six
  simp only [e]
  rfl

variable {X S T n k q b : ℕ}
theorem atBin (T k : ℕ) :
    G.get T (Nat.add (Nat.mul k 2304) 1764) = mat (G.mat T k) 36 36 := by
  change G.get T (k*2304+1764) = slot 96 (slot (96*2304) T k) 1764
  rw [inner _ _ _ _ _ (by decide),mul_comm k];rfl

theorem readRadial (h : G.radial X (G.six S) T n = true) (hk : k<n) :
    G.allGE 6 (block X k+G.H2*G.ones 6) (G.six S+mat (G.mat T k) 36 36*G.ones 6) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [G.radial,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|e
    · rw [← atBin]; exact h.1
    · exact ih h.2 e

theorem radial (h : G.radial X (G.six S) T n = true) (hk : k<n)
    (u : Small 6 (block X k)) (v : Small 3 S) (w : Small 2304 (G.mat T k)) (hq : q<6) :
    price (G.mat T k) 36 36 + (money (G.get S (j q))+money (G.get S (l q))) ≤
      money (G.get (block X k) (5-q)) := by
  have f : block X k+G.H2*G.ones 6 = packSum 96 6 (fun i => G.get (block X k) i+G.H2) := by
    rw [packSum_add,← rep u.1,scalar']
  have g : G.six S+mat (G.mat T k) 36 36*G.ones 6 =
      packSum 96 6 (fun i => sides S (5-i) + mat (G.mat T k) 36 36) := by
    rw [packSum_add,six,scalar']
  have z := all_le f g (fun i hi => by have := u.2 i hi; unfold G.H2;omega)
    (fun i hi => by
      obtain ⟨a,b⟩ := pair_range (by omega : 5-i<6)
      have := v.2 _ a;have := v.2 _ b;have := w.2 (48*36+36) (by decide)
      unfold sides mat;omega) (readRadial h hk) (5-q) (by omega)
  rw [show 5-(5-q)=q by omega,sides,show G.H2 = 2*G.H by decide] at z
  have t : (G.get S (j q):ℝ)+G.get S (l q)+mat (G.mat T k) 36 36 ≤
      G.get (block X k) (5-q)+(2:ℝ)*G.H := by exact_mod_cast z
  unfold price money
  linarith only [t]
end
end T31.Words
