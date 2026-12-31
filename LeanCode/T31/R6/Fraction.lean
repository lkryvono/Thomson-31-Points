module
public import T31.R6.OuterBound
public import T31.R6.Rail

@[expose] public section

namespace T31.Rims
open Face Two
set_option maxHeartbeats 800000
structure RP where
  n : Poly
  den : ℕ
  pos : 0 < den
namespace RP
def add (p q : RP) : RP :=
  ⟨Two.add (Two.smul q.den p.n) (Two.smul p.den q.n),p.den*q.den,Nat.mul_pos p.pos q.pos⟩
def neg (p : RP) : RP := ⟨Two.smul (-1) p.n,p.den,p.pos⟩
def sub (p q : RP) := p.add q.neg
def mul (p q : RP) : RP := ⟨Two.mul p.n q.n,p.den*q.den,Nat.mul_pos p.pos q.pos⟩
def con (x : ℤ) : RP := ⟨[x],1,by decide⟩
def half (p : RP) : RP := ⟨p.n,2*p.den,Nat.mul_pos (by decide) p.pos⟩
def square (p : RP) := p.mul p
def eighth (p : RP) := p.square.square.square
def d (p : RP) : RP := ⟨Two.der p.n,p.den,p.pos⟩
def timesR2 (p : RP) : RP := ⟨0::0::p.n,p.den,p.pos⟩

noncomputable section
def atR (p : RP) (r : ℝ) := ev p.n r / p.den
theorem posR (p : RP) : (0:ℝ) < p.den := by exact_mod_cast p.pos

@[simp] theorem eval_add (p q : RP) (r : ℝ) : (p.add q).atR r = p.atR r + q.atR r := by
  simp only [atR,add,ev_add,ev_smul,Int.cast_natCast,Nat.cast_mul]
  field_simp [p.posR.ne',q.posR.ne']
@[simp] theorem eval_neg (p : RP) (r : ℝ) : p.neg.atR r = -p.atR r := by
  simp [atR,neg,ev_smul,neg_div]
@[simp] theorem eval_sub (p q : RP) (r : ℝ) : (p.sub q).atR r = p.atR r - q.atR r := by
  simp [sub,sub_eq_add_neg]
@[simp] theorem eval_mul (p q : RP) (r : ℝ) : (p.mul q).atR r = p.atR r * q.atR r := by
  simp only [atR,mul,ev_mul,Nat.cast_mul,div_mul_div_comm]
@[simp] theorem eval_con (x : ℤ) (r : ℝ) : (con x).atR r = x := by simp [atR,con]
@[simp] theorem eval_half (p : RP) (r : ℝ) : p.half.atR r = p.atR r/2 := by
  simp [atR,half]
  ring
@[simp] theorem eval_square (p : RP) (r : ℝ) : p.square.atR r = (p.atR r)^2 := by
  rw [square,eval_mul,pow_two]
@[simp] theorem eval_eighth (p : RP) (r : ℝ) : p.eighth.atR r = (p.atR r)^8 := by
  rw [eighth,eval_square,eval_square,eval_square];ring
@[simp] theorem eval_r2 (p : RP) (r : ℝ) : p.timesR2.atR r = p.atR r * r^2 := by
  simp only [timesR2,atR,ev_cons,Int.cast_zero];ring

theorem atR_deriv (p : RP) (r : ℝ) : HasDerivAt p.atR (p.d.atR r) r :=
  (ev_der p.n r).div_const _

def jet (p : RP) : Jet := ⟨p.atR,p.d.atR,p.d.d.atR⟩
theorem jet_at (p : RP) (r : ℝ) : p.jet.At r := ⟨p.atR_deriv r,p.d.atR_deriv r⟩

theorem jet_unique {j k : Jet} (h : ∀ r, j.v r = k.v r)
    (hj : ∀ r, 0<r → j.At r) (hk : ∀ r, 0<r → k.At r) {r : ℝ} (hr : 0<r) :
    j.dd r = k.dd r := by
  have eq (s : ℝ) (hs : 0<s) : j.d s = k.d s := by
    have d := (hj s hs).1
    rw [funext h] at d
    exact d.unique (hk s hs).1
  have e : j.d =ᶠ[nhds r] k.d := Filter.eventually_of_mem (lt_mem_nhds hr) (fun s hs => eq s hs)
  exact (hj r hr).2.unique ((hk r hr).2.congr_of_eventuallyEq e)
end
end RP
end T31.Rims
