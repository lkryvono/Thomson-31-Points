module
public import T31.Spread13

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CAP Lanes
noncomputable section

def money (x : ℕ) := (x:ℝ)-G.H
def mat (A i j : ℕ) := G.get A (48*i+j)
theorem byCol_eq {y : ℕ} (h : Short 48 y) :
    G.byCol y = packSum 96 2304 (fun i => G.get y (i%48)) :=
  spread_repeat (n:=48) (by decide) h

variable {x y A i j : ℕ}
theorem small_row (h : Small 2304 A) (hi : i<48) : Small 48 (field A 4608 i) := by
  refine ⟨slot_lt 4608 _ _,?_⟩
  intro j hj
  change slot 96 (slot (96*48) A i) j < _
  rw [inner _ _ _ _ _ hj]
  exact h.2 _ (by omega)

theorem row_get (A i : ℕ) (hj : j<48) :
    G.get (field A 4608 i) j = mat A i j := inner _ 96 48 _ _ hj
theorem step_nat (u : Small 48 x) (v : Small 2304 A) (e : G.step x A y = true)
    (hi : i<48) (hj : j<48) :
    Small 48 y ∧ G.get y j + G.H ≤ G.get x i + mat A i j := by
  rw [G.step,Bool.and_eq_true] at e
  have t := small_of e.1
  have f : G.byRow x + A = packSum 96 2304 (fun a => G.get x (a/48) + G.get A a) := by
    rw [byRow_eq,packSum_add,← rep v.1]
  have g : G.byCol y + G.H*G.ones 2304 =
      packSum 96 2304 (fun a => G.get y (a%48) + G.H) := by
    rw [byCol_eq t.1,scalar',packSum_add]
  have d := all_le f g (fun a ha => by
      have := u.2 (a/48) (by omega)
      have := v.2 a ha
      omega)
    (fun a _ => by have := t.2 (a%48) (by omega);unfold G.H;omega)
    e.2 (48*i+j) (by omega)
  rw [show (48*i+j)%48=j by omega,show (48*i+j)/48=i by omega] at d
  exact ⟨t,d⟩
theorem step (u : Small 48 x) (v : Small 2304 A) (e : G.step x A y = true)
    (hi : i<48) (hj : j<48) :
    Small 48 y ∧ money (G.get y j) ≤ money (G.get x i) + money (mat A i j) := by
  obtain ⟨t,d⟩ := step_nat u v e hi hj
  have f : (G.get y j:ℝ)+G.H ≤ (G.get x i:ℝ)+mat A i j := by exact_mod_cast d
  unfold money
  exact ⟨t,by linarith only [f]⟩

end
end T31.Words
