module
public import T31.NodeInterp10
public import T31.NodeShape10
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 620

theorem w_nonneg10 (d : Data) (dr : ℕ) (x : ℝ) :
    0 ≤ 2*(fees d dr x).halfW := by
  have v : 0 ≤ pieceFun d (weight40 d d.w (dr/2)) x := by
    unfold pieceFun
    split
    next h =>
      have t := h.choose_spec.pos
      unfold pieceMix mixR weight40
      have u := sub_nonneg.mpr t.2
      have p := t.1
      have s := scale_pos
      positivity
    next => exact le_rfl
  have eq : (fees d dr x).halfW = pieceFun d (weight40 d d.w (dr/2)) x / 2 := by
    by_cases h : linked d (dr/2) = true <;> simp [fees,h]
  rw [eq]
  positivity

theorem wr_nonneg10 {X : Segment} (v : X.Valid) (d : Data) (dr : ℕ)
    {x κ : ℝ} (p : X.inside x) (q : κ ≤ X.lo^2) :
    0 ≤ 2*(fees d dr x).halfW*(x^2-κ) := by
  have a : 0 ≤ X.lo := by linarith [v.1]
  exact mul_nonneg (w_nonneg10 ..) (sub_nonneg.mpr (q.trans (pow_le_pow_left₀ a p.1 2)))

/-- Arithmetic on scalar controls, with a bound on each intermediate word. -/
def Cap10 (x u : ℕ) := x < 2^u
theorem Cap10.plus {x y u v : ℕ} (a : Cap10 x u) (b : Cap10 y v) :
    Cap10 (Nat.add x y) (max u v + 1) := by
  unfold Cap10 at *
  rw [pow_succ]
  have p := a.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left u v))
  have q := b.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right u v))
  change x + y < _
  omega
theorem Cap10.times {x y u v : ℕ} (a : Cap10 x u) (b : Cap10 y v) :
    Cap10 (Nat.mul x y) (u+v) := by
  unfold Cap10 at *
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt a b

/-- Nine values packed with stride 576. -/
structure Strided10 (x : ℕ) (f : ℕ → ℕ) (u : ℕ) : Prop where
  code : x = pack 576 9 f
  small : Fits u 9 f

namespace Strided10
variable {x y u v i z : ℕ} {f g : ℕ → ℕ}

theorem plus (a : Strided10 x f u) (b : Strided10 y g v) :
    Strided10 (Nat.add x y) (fun j => Nat.add (f j) (g j)) (max u v + 1) := by
  constructor
  · rw [a.code,b.code]
    change pack 576 9 f + pack 576 9 g = pack 576 9 (fun j => f j + g j)
    simp only [pack,mul_add,Finset.sum_add_distrib]
  exact fun j h => Cap10.plus (a.small j h) (b.small j h)
theorem scaleL (a : Cap10 x u) (b : Strided10 y g v) :
    Strided10 (Nat.mul x y) (fun j => Nat.mul x (g j)) (u+v) := by
  constructor
  · rw [b.code]
    change x * pack 576 9 g = pack 576 9 (fun j => x * g j)
    simp only [pack,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  exact fun j h => Cap10.times a (b.small j h)
theorem scaleR (b : Strided10 y g v) (a : Cap10 x u) :
    Strided10 (Nat.mul y x) (fun j => Nat.mul (g j) x) (v+u) := by
  rw [show Nat.mul y x = Nat.mul x y from Nat.mul_comm _ _,show (fun j => Nat.mul (g j) x) =
    (fun j => Nat.mul x (g j)) from funext fun _ => Nat.mul_comm _ _,Nat.add_comm v u]
  exact scaleL a b

theorem cmp (a : Strided10 x f u) (b : Strided10 y g v)
    (hu : u ≤ 575) (hv : v ≤ 575)
    (hit : z.testBit (576*i+575)=true) (lt : i<9) (eq : Node10.geW x y z = true) :
    g i ≤ f i := by
  rw [a.code,b.code] at eq
  exact ge10 (fits_to a.small hu) (fits_to b.small hv) eq hit lt
end Strided10
end
end T31.Node
