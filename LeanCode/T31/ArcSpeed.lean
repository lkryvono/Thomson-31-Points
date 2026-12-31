module
public import T31.Speed
public import T31.Arc4
public import T31.Rounding4

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000
namespace T31.One.Arc
open Real Speed
noncomputable section

def Band (x : ℝ) (a b : ℕ) := (a:ℝ) ≤ x*S ∧ x*S ≤ b
theorem sPos : 0 < S := by decide
theorem pos : 0 < (S:ℝ) := by exact_mod_cast sPos

theorem initial (x y : ℕ) (hy : 0 < y) : Band ((x:ℝ)/y) (x*S/y) (above (x*S) y) := by
  have a := floor_div (x*S) hy
  have b := ceil_div (x*S) hy
  rw [Nat.cast_mul] at a b
  rw [Band,div_mul_eq_mul_div]
  exact ⟨a,b⟩

theorem Band.mul {x y : ℝ} {a b c d : ℕ} (u : Band x a b) (v : Band y c d) :
    Band (x*y) (a*c/S) (above (b*d) S) := by
  have f := floor_div (a*c) sPos
  have g := ceil_div (b*d) sPos
  rw [Nat.cast_mul] at f g
  have nx := le_trans (Nat.cast_nonneg (α:=ℝ) _) u.1
  have ny := le_trans (Nat.cast_nonneg (α:=ℝ) _) v.1
  constructor
  · apply f.trans
    rw [div_le_iff₀ pos,show x*y*S*S=x*S*(y*S) by ring]
    exact mul_le_mul u.1 v.1 (by positivity) nx
  apply le_trans _ g
  rw [le_div_iff₀ pos,show x*y*S*S=x*S*(y*S) by ring]
  exact mul_le_mul u.2 v.2 ny (by positivity)

theorem term {x : ℝ} {a b k : ℕ} (u : Band (x^k) a b) (hk : 0 < k) :
    ((a/k:ℕ):ℝ) ≤ mon k x * S ∧ mon k x * S ≤ above b k := by
  rw [mon,div_mul_eq_mul_div]
  exact ⟨(floor_div a hk).trans (div_le_div_of_nonneg_right u.1 (by positivity)),
    (div_le_div_of_nonneg_right u.2 (by positivity)).trans (ceil_div b hk)⟩

theorem shift {x : ℝ} {a b c d k : ℕ} (u : Band (x^k) a b) (v : Band (x^2) c d) :
    Band (x^(k+2)) (a*c/S) (above (b*d) S) := by
  rw [pow_add]
  exact u.mul v

theorem ssStep (ll hh n : Nat) :
    series ll hh (n+1) =
    (fun k x y p =>
     let u := Nat.div (Nat.mul x ll) S
     let v := above (Nat.mul y hh) S
     let q := Nat.sub (Nat.add p (Nat.div x k)) (above v (Nat.add k 2))
     series ll hh n (Nat.add k 4) (Nat.div (Nat.mul u ll) S) (above (Nat.mul v hh) S) q) := rfl
theorem sStep (l h n k a b p : ℕ) :
    series l h (n+1) k a b p = series l h n (k+4) (a*l/S*l/S)
      (above (above (b*h) S*h) S) (p+a/k-above (above (b*h) S) (k+2)) := by
  exact congrFun (congrFun (congrFun (congrFun (ssStep l h n) k) a) b) p
theorem tStep (l h n k a b p : ℕ) :
    small.go l h (n+1) k a b p = small.go l h n (k+4) (a*l/S*l/S)
      (above (above (b*h) S*h) S) (p+above b k-a*l / S / (k+2)) := rfl

theorem lower_series {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) {l h : ℕ} (sq : Band (x^2) l h)
    (n m a b p : ℕ) (ib : Band (x^(4*m+1)) a b) (partialSum : (p:ℝ) ≤ C + poly m x * S) :
    (series l h n (4*m+1) a b p:ℝ) ≤ C + poly (m+n) x * S := by
  induction n generalizing m a b p with
  | zero => exact partialSum
  | succ n ih =>
    have step := shift ib sq
    have step2 := shift step sq
    rw [show 4*m+1+2+2=4*(m+1)+1 by omega] at step2
    rw [sStep,show (4*m+1)+4 = 4*(m+1)+1 by omega,show m+n.succ = m+1+n by omega]
    refine ih (m+1) _ _ _ step2 ?_
    apply sub_down (add_nonneg (by positivity) (mul_nonneg (poly_nonneg hx h1 _) pos.le))
    rw [Nat.cast_add]
    rw [poly]
    linarith only [partialSum,(term ib (by omega)).1,(term step (by omega)).2]

theorem upper_series {x : ℝ} {l h : ℕ} (sq : Band (x^2) l h)
    (n m a b p : ℕ) (ib : Band (x^(4*m+1)) a b) (partialSum : poly m x * S ≤ p) :
    poly (m+n) x * S + 1 ≤ (small.go l h n (4*m+1) a b p:ℝ) := by
  induction n generalizing m a b p with
  | zero =>
    change poly m x * S + 1 ≤ ((p+1:ℕ):ℝ)
    push_cast
    linarith only [partialSum]
  | succ n ih =>
    have step := shift ib sq
    have step2 := shift step sq
    rw [show 4*m+1+2+2=4*(m+1)+1 by omega] at step2
    rw [tStep,show (4*m+1)+4 = 4*(m+1)+1 by omega,show m+n.succ = m+1+n by omega]
    refine ih (m+1) _ _ _ step2 ?_
    apply le_trans _ (sub_up _ _)
    rw [Nat.cast_add]
    rw [poly]
    linarith only [partialSum,(term ib (by omega)).2,(term step (by omega)).1]
end
end T31.One.Arc
