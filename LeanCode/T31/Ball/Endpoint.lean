module
public import T31.Ball.Halves
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

/-! A finite polynomial witness suffices for one endpoint of one sign of u=r-s.
All comparisons in Envelope are on coefficients. The identity is polynomial equality. -/
noncomputable section
namespace T31.Ball.Bern
set_option Elab.async false
set_option maxHeartbeats 1200000

theorem curve_mono {n : ℕ} {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) {f g : ℕ → ℝ}
    (h : ∀ i, i ≤ n → f i ≤ g i) : curve n u f ≤ curve n u g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [curve,curve]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun i hi => h i (by omega))) (sub_nonneg.mpr hu.2))
      (mul_le_mul_of_nonneg_left (ih (fun i hi => h (i+1) (by omega))) hu.1)

theorem scale_curve (c u : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    c * curve n u f = curve n u (fun i => c * f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [curve,curve,← ih,← ih]
    unfold mix
    ring

abbrev P := MvPolynomial Bool ℝ
def symbolic : ℕ → P → (ℕ → P) → P
| 0,_,f => f 0
| n+1,t,f => (1-t)*symbolic n t f + t*symbolic n t (fun i => f (i+1))

open MvPolynomial
theorem ev_symbolic (n : ℕ) (t : P) (f : ℕ → P) (a : Bool → ℝ) :
    eval a (symbolic n t f) = curve n (eval a t) (fun i => eval a (f i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [symbolic,curve,map_add,map_mul,map_mul,map_sub,map_one,ih,ih]; rfl

def patch (c : ℕ → ℕ → ℝ) : P :=
  symbolic 4 (X false) fun j => symbolic 11 (X true) fun i => C (c i j)

theorem ev_patch (c : ℕ → ℕ → ℝ) (x y : ℝ) :
    eval (fun b => if b then x else y) (patch c) =
    curve 4 y (fun j => curve 11 x (fun i => c i j)) := by
  simp only [patch,ev_symbolic,eval_X,eval_C,Bool.false_eq_true,↓reduceIte]

structure Envelope (p : P) where
  z : ℕ
  ok : root z = true
  c : ℕ → ℕ → ℝ
  polynomial : patch c = p
  coeff : ∀ i, i ≤ 11 → ∀ j, j ≤ 4 → 64 * entry 70 z (12*j+i) ≤ c i j

theorem envelope_ok {p : P} (d : Envelope p) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ eval (fun b => if b then x else y) p := by
  rw [← d.polynomial,ev_patch]
  apply le_trans (root_sound d.ok hx hy)
  change 64 * curve 4 y (fun j => curve 11 x (fun i => entry 70 d.z (12*j+1*i))) ≤ _
  rw [scale_curve]
  refine curve_mono hy fun j hj => ?_
  rw [scale_curve]
  exact curve_mono hx fun i hi => by rw [one_mul]; exact d.coeff i hi j hj

def numP {A : Type} [CommRing A] (c : ℝ → A) (γ s : ℝ) (b : Fin 11 → ℝ) (r p q l : A) :=
  let poly := q*(c (b 0)+c (b 2)*p+c (b 4)*q+c (b 5)*p^2) +
      p^2*(c (b 1)+c (b 3)*p+c (b 6)*p^2) +
      l*(c (b 7)+c (b 8)*p+c (b 9)*q+c (b 10)*p^2)
  let m := l+q*c (1/2)
  (1+2*c γ)*4*(c s-r)*r^2*c s^2 +
    (1+c γ)*r^3*(c s^2*m+4*p) - c γ*c s^3*(r^2*m-4*(p+q)) - 4*c s^3*r^3*poly

theorem num_eq (γ s r p q l : ℝ) (b : Fin 11 → ℝ) (hs : 0 < s) (hr : 0 < r) :
    numP id γ s b r p q l = 4*s^3*r^3*(truth γ s r p q l - pol b p q l) := by
  simp only [numP,id_eq,truth,pol]
  field_simp

def sideP {A : Type} [CommRing A] (c : ℝ → A) (γ R s δ ξ : ℝ) (b : Fin 11 → ℝ)
    (top : Bool) (x y : A) :=
  let u := c δ*x
  let t := y*(2*c R-(1+2*c ξ)*u^2)
  let q := u^2+t
  let l := if top then c R-q*c (1/2) else c ξ*u^2
  numP c γ s b (c s+u) (c s*u-t*c (1/2)) q l

def side (γ R s δ ξ : ℝ) (b : Fin 11 → ℝ) (top : Bool) : P :=
  sideP C γ R s δ ξ b top (X true) (X false)

theorem eval_side (γ R s δ ξ : ℝ) (b : Fin 11 → ℝ) (top : Bool) (x y : ℝ) :
    eval (fun j => if j then x else y) (side γ R s δ ξ b top) =
    sideP id γ R s δ ξ b top x y := by
  cases top <;> simp only [side,sideP,numP,id_eq,map_sub,map_mul,map_add,map_pow,
    eval_C,eval_X,map_one,eval_ofNat,Bool.false_eq_true,↓reduceIte]

theorem endpoint {γ R s δ ξ x y u t q r : ℝ} {b : Fin 11 → ℝ} {top : Bool}
    (h : Envelope (side γ R s δ ξ b top)) (hs : 0 < s) (hr : 0 < r)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hu : u = δ*x) (ht : t = y*(2*R-(1+2*ξ)*u^2)) (hq : q = u^2+t) (hru : r=s+u) :
    let l := if top then R-q/2 else ξ*u^2
    let p := (r^2-s^2-q)/2
    0 ≤ truth γ s r p q l - pol b p q l := by
  have a := envelope_ok h hx hy
  rw [eval_side] at a
  unfold sideP at a
  simp only [id_eq,← hu,← ht,← hq,← hru,← div_eq_mul_one_div,num_eq _ _ _ _ _ _ _ hs hr] at a
  have hp : (r^2-s^2-q)/2 = s*u-t/2 := by rw [hq,hru]; ring
  dsimp only
  rw [hp]
  exact nonneg_of_mul_nonneg_right a (by positivity)
end T31.Ball.Bern
