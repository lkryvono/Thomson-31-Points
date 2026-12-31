module
public import T31.FaceCell
public import T31.PriceForm

@[expose] public section

/-! P10. Jets for a single chord coordinate. These are functions on a
chosen smooth branch. At a shared endpoint only values must agree. -/
namespace T31.Face
open Real CaseGeometry
noncomputable section

structure Jet where
  v : ℝ → ℝ
  d : ℝ → ℝ
  dd : ℝ → ℝ

namespace Jet

def At (f : Jet) (t : ℝ) : Prop :=
  HasDerivAt f.v (f.d t) t ∧ HasDerivAt f.d (f.dd t) t

def add (f g : Jet) : Jet :=
  ⟨fun t => f.v t + g.v t,fun t => f.d t + g.d t,fun t => f.dd t + g.dd t⟩
def scale (a : ℝ) (f : Jet) : Jet :=
  ⟨fun t => a * f.v t,fun t => a * f.d t,fun t => a * f.dd t⟩
def mul (f g : Jet) : Jet :=
  ⟨fun t => f.v t * g.v t,fun t => f.d t * g.v t + f.v t * g.d t,
   fun t => f.dd t * g.v t + 2*f.d t*g.d t + f.v t * g.dd t⟩
def comp (f g : Jet) : Jet :=
  ⟨fun t => f.v (g.v t),fun t => f.d (g.v t) * g.d t,
    fun t => f.dd (g.v t)*(g.d t)^2 + f.d (g.v t)*g.dd t⟩
def constant (a : ℝ) : Jet := ⟨fun _ => a,fun _ => 0,fun _ => 0⟩
def linear : Jet := ⟨id,fun _ => 1,fun _ => 0⟩
def square : Jet := ⟨fun t => t^2,fun t => 2*t,fun _ => 2⟩
def recip : Jet := ⟨fun t => t⁻¹,fun t => -(t^2)⁻¹,fun t => 2/t^3⟩
def dot : Jet := ⟨fun r => 1-r^2/2,fun r => -r,fun _ => -1⟩

variable {f g : Jet} {t : ℝ}
theorem At.add (hf : f.At t) (hg : g.At t) : (f.add g).At t :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩
theorem At.scale (a : ℝ) (hf : f.At t) : (scale a f).At t :=
  ⟨hf.1.const_mul a,hf.2.const_mul a⟩
theorem At.mul (hf : f.At t) (hg : g.At t) : (f.mul g).At t := by
  refine ⟨hf.1.mul hg.1,?_⟩
  apply ((hf.2.mul hg.1).add (hf.1.mul hg.2)).congr_deriv
  simp only [Jet.mul]; ring
theorem At.comp (hf : f.At (g.v t)) (hg : g.At t) : (f.comp g).At t := by
  refine ⟨hf.1.comp t hg.1,?_⟩
  apply ((hf.2.comp t hg.1).mul hg.2).congr_deriv
  simp only [Jet.comp,Function.comp_apply]; ring
theorem constant_at (c t : ℝ) : (constant c).At t :=
  ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
theorem linear_at (t : ℝ) : linear.At t :=
  ⟨hasDerivAt_id _,hasDerivAt_const _ _⟩
theorem square_at (t : ℝ) : square.At t :=
  ⟨deriv_sq _,by simpa [square] using (hasDerivAt_id' t).const_mul 2⟩
theorem recip_at (ht : t ≠ 0) : recip.At t := by
  constructor
  · apply ((hasDerivAt_id' t).fun_inv ht).congr_deriv
    simp [recip, div_eq_mul_inv]
  · apply (((deriv_sq t).fun_inv (pow_ne_zero 2 ht)).neg).congr_deriv
    dsimp [recip];field_simp
theorem dot_at (t : ℝ) : dot.At t :=
  ⟨(((deriv_sq t).div_const 2).const_sub 1).congr_deriv (by dsimp [dot];ring),
    (hasDerivAt_id' t).neg⟩

def own (x y : ℝ) : Jet :=
  ⟨fun z => angle z x y,fun z => -(1 / √(Δ z x y)),
    fun z => (x*y-z)/(Δ z x y * √(Δ z x y))⟩
def off (z y : ℝ) : Jet :=
  ⟨fun x => angle z x y,fun x => (y-x*z)/((1-x^2)*√(Δ z x y)),
    fun x => ((x*z-y)*(y*z-x)*(1-x^2) - (2*x*(x*z-y)+z*(1-x^2))*Δ z x y) /
      ((1-x^2)^2*(Δ z x y * √(Δ z x y)))⟩

theorem own_at {z x y : ℝ} (hx : x^2<1) (hy : y^2<1) (h : 0<Δ z x y) :
    (own x y).At z := ⟨angle_own hx hy h,second_own h⟩
theorem off_at {z x y : ℝ} (hx : x^2<1) (hy : y^2<1) (h : 0<Δ z x y) :
    (off z y).At x := ⟨angle_off hx hy h,second_off hx h⟩

theorem curved {a b C : ℝ} {v : ℝ → ℝ} (ab : a < b)
    (val : ∀ t ∈ Set.Icc a b, v t = f.v t)
    (valid : ∀ t ∈ Set.Icc a b, f.At t)
    (bound : ∀ t ∈ Set.Icc a b, f.dd t ≤ C) : Curved v a b C := by
  intro t ht
  rw [val _ (Set.left_mem_Icc.mpr ab.le),val _ (Set.right_mem_Icc.mpr ab.le),val t ht]
  exact curved_of_deriv ab (fun u hu => (valid u hu).1) (fun u hu => (valid u hu).2) bound t ht
end Jet
end
end T31.Face

-- The local theorem audit includes private lemmas.
