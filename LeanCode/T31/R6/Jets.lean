module
public import T31.TwoLegendre
public import T31.ChordCurvature

@[expose] public section

/-! Common one-dimensional algebraic functions for the face certificates.
The two values at C are different. Smoothness is global on positive chords,
whereas matching uses the actual side selected by the physical point. -/
namespace T31.Face.Coeff
open Jet Finset
noncomputable section
set_option maxHeartbeats 1500000

variable (c : Coeff)
def harmonic (k : ℕ) (z : ℝ) :=
  ∑ l ∈ range (c.degree+1), c.h l * Zonal.D l k z
def harmonicJet : Jet := ⟨c.harmonic 0,c.harmonic 1,c.harmonic 2⟩
theorem harmonic_deriv (k : ℕ) (z : ℝ) :
    HasDerivAt (c.harmonic k) (c.harmonic (k+1) z) z :=
  HasDerivAt.fun_sum fun l _ => (Two.D_deriv_all l k z).const_mul _
theorem harmonic_at (z : ℝ) : c.harmonicJet.At z :=
  ⟨c.harmonic_deriv 0 z,c.harmonic_deriv 1 z⟩

def minus (f g : Jet) := f.add (scale (-1) g)
def sq (j : Jet) := j.mul j
def pad := scale (1/0.105) (minus linear (constant 0.747))
def qJet := scale (1/c.L) (minus linear (constant C))
def lamJet := (constant 0.94).add (scale 0.934 (minus linear (constant C)))
def WJet := sq (sq (sq (minus (constant 1) c.qJet)))
def mixJet (a b : ℝ) := (constant b).add (scale (a-b) c.WJet)
def slopeJet := c.mixJet c.b c.d
def interceptJet := c.mixJet c.a c.c
def boundJet := (minus (constant 4) (scale 8 lamJet)).add
  ((minus (constant 4) square).mul (sq lamJet))
def MJet := scale (1/2) <|
  ((scale c.m₀ (sq (minus (constant 1) c.qJet))).add
    (scale (2*c.m₁) (c.qJet.mul (minus (constant 1) c.qJet)))).add (scale c.m₂ (sq c.qJet))

def shortG (zone : ℕ) := if zone = 0 then constant 0 else sq pad
def adjust (zone : ℕ) := if zone = 2 then
    scale (1/2) (minus c.interceptJet (c.slopeJet.mul boundJet))
  else scale (c.κ/2) ((shortG zone).mul ((constant 0.980).add square))
def φ (zone : ℕ) := (scale (1/2) (minus recip (c.harmonicJet.comp dot))).add (c.adjust zone)
def β (zone : ℕ) := if zone = 2 then scale (-1) (c.slopeJet.mul lamJet)
  else scale (-c.κ) (shortG zone)
def μ (zone : ℕ) := if zone = 2 then c.MJet else constant 0
def branch (zone : ℕ) (tr : Jet) (w : ℝ) : Branch := ⟨c.φ zone,c.β zone,c.μ zone,tr,w⟩

def applies (zone : ℕ) (r : ℝ) :=
  (zone=0 ∧ r ≤ 0.747) ∨ (zone=1 ∧ 0.747 ≤ r ∧ r ≤ C) ∨ (zone=2 ∧ C < r)

theorem basic_at (zone : ℕ) {r : ℝ} (hr : 0<r) :
    (c.φ zone).At r ∧ (c.β zone).At r ∧ (c.μ zone).At r := by
  simp only [φ,β,μ,adjust,MJet,slopeJet,interceptJet,boundJet,mixJet,lamJet,
    WJet,qJet,shortG,pad,sq,minus]
  split_ifs <;> refine ⟨?_,?_,?_⟩
  all_goals
    repeat' first | apply At.add | apply At.mul | apply At.scale | apply At.comp | exact constant_at _ _ | exact c.harmonic_at _ | exact dot_at _ | exact linear_at _ | exact square_at _ | exact recip_at hr.ne'

theorem branch_at (zone : ℕ) {tr : Jet} {r : ℝ} (w : ℝ) (hr : 0<r) (ht : tr.At r) :
    (c.branch zone tr w).At r :=
  ⟨(c.basic_at zone hr).1,(c.basic_at zone hr).2.1,(c.basic_at zone hr).2.2,ht⟩

theorem long_values (r : ℝ) :
    (c.adjust 2).v r = (c.price.intercept r - c.price.slope r * c.price.bound r 0)/2 ∧
    (c.β 2).v r = -(c.price.slope r*c.price.lam r) ∧ (c.μ 2).v r = c.price.M r := by
  simp only [β,μ,adjust,MJet,slopeJet,interceptJet,boundJet,mixJet,lamJet,
    WJet,qJet,sq,minus,ite_true,Jet.add,Jet.mul,scale,linear,square,constant,
    Price.intercept,Price.slope,Price.bound,price,q,id]
  constructor
  · ring
  constructor <;> ring

theorem rem_value (r : ℝ) (zone : ℕ) :
    (c.φ zone).v r = c.price.rem r/2 + (c.adjust zone).v r := by
  change 1/2*(r⁻¹ + -1*c.price.H (1-r^2/2)) + _ = _
  unfold Price.rem;ring

theorem branch_matches {zone : ℕ} (tr : Jet) (w : ℝ) {r : ℝ} (h : applies zone r) :
    (c.branch zone tr w).Matches c.price r := by
  simp only [Branch.Matches,branch,rem_value]
  rcases h with ⟨rfl,z⟩|⟨rfl,z,s⟩|⟨rfl,z⟩
  · have s : r ≤ C := by unfold C;linarith
    have low : (r-C+0.105)/0.105 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by unfold C;linarith) (by norm_num)
    simp only [price,max_eq_left low]
    norm_num [s,adjust,β,μ,shortG,Jet.mul,Jet.add,scale,constant]
  · have high : 0 ≤ (r-C+0.105)/0.105 := div_nonneg (by unfold C;linarith) (by norm_num)
    simp only [price,max_eq_right high]
    norm_num [s,adjust,β,μ,shortG,Jet.mul,Jet.add,scale,constant,
      sq,pad,minus,linear,square]
    unfold C
    constructor <;> ring_nf <;> simp
  · simp only [if_neg (not_le.mpr z),(c.long_values r).1,(c.long_values r).2.1,(c.long_values r).2.2,
      and_self]

end
end T31.Face.Coeff
