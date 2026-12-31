module
public import T31.R6.Fraction

@[expose] public section
namespace T31.Rims.Outer
open Face Two
set_option maxHeartbeats 1500000
abbrev Unit : ℕ := 10000000000

structure Radius where
  n : ℕ
  pos : 0 < n
noncomputable def Radius.len (L : Radius) : ℝ := L.n / P16.S

namespace Table
variable (t : Table) (L : Radius)
def q : RP := ⟨[-8520000000,10000000000],L.n,L.pos⟩
def u : RP := (RP.con 1).sub (q L)
def f (a b : ℤ) := (RP.con b).add ((RP.con (a-b)).mul (u L).eighth)
def slope := f L t.inputs.b t.inputs.d
def inter := f L t.inputs.a t.inputs.c
def lam : RP := ⟨[144232,934000],1000000,by decide⟩
def bound : RP := ((RP.con 4).sub ((RP.con 8).mul lam)).add
  (RP.mul ((RP.con 4).sub (RP.con 1).timesR2) lam.square)
def ramp : RP := ⟨[-747,1000],105,by decide⟩
def shortG (z : ℕ) := if z = 0 then RP.con 0 else ramp.square
def tau : RP := ⟨[98,0,100],100,by decide⟩
def adj (z : ℕ) := if z=2 then ((t.inter L).sub ((t.slope L).mul bound)).half
  else (((RP.con t.inputs.k).mul (shortG z)).mul tau).half
def A (z : ℕ) := (t.adj L z).sub (RP.half ⟨t.raw,590295810358705651712,by decide⟩)
def B (z : ℕ) := if z=2 then ((t.slope L).mul lam).neg
  else ((RP.con t.inputs.k).mul (shortG z)).neg
def M (z : ℕ) := if z=2 then
    (((RP.con t.inputs.u).mul (u L).square).add
      (((RP.con (2*t.inputs.v)).mul (q L)).mul (u L))).add
      ((RP.con t.inputs.w).mul (q L).square) |>.half
  else RP.con 0

noncomputable section
def c := t.coefficients L.len
theorem q_eq (r : ℝ) : (q L).atR r = (t.c L).q r := by
  change _ = (r - C) / L.len
  norm_num [q,RP.atR,Radius.len,C,P16.S]
  ring

theorem u_eq (r : ℝ) : (u L).atR r = 1 - (t.c L).q r := by
  rw [u,RP.eval_sub,RP.eval_con,q_eq t];norm_num
theorem slope_eq (r : ℝ) : (t.slope L).atR r = P16.S*(t.c L).price.slope r := by
  simp only [slope,f,RP.eval_add,RP.eval_mul,RP.eval_con,RP.eval_eighth,u_eq t,
    Price.slope,Coeff.price,Int.cast_sub]
  change _ = P16.S*((1-(t.c L).q r)^8*((t.inputs.b:ℝ)/P16.S) +
    (1-(1-(t.c L).q r)^8)*((t.inputs.d:ℝ)/P16.S))
  field_simp [P16.pos.ne'];ring
theorem inter_eq (r : ℝ) : (t.inter L).atR r = P16.S*(t.c L).price.intercept r := by
  simp only [inter,f,RP.eval_add,RP.eval_mul,RP.eval_con,RP.eval_eighth,u_eq t,
    Price.intercept,Coeff.price,Int.cast_sub]
  change _ = P16.S*((1-(t.c L).q r)^8*((t.inputs.a:ℝ)/P16.S) +
    (1-(1-(t.c L).q r)^8)*((t.inputs.c:ℝ)/P16.S))
  field_simp [P16.pos.ne'];ring

theorem lam_eq (r : ℝ) : lam.atR r = (t.c L).price.lam r := by
  norm_num [lam,RP.atR,Coeff.price,C];ring
theorem bound_eq (r : ℝ) : bound.atR r = (t.c L).price.bound r 0 := by
  simp only [bound,RP.eval_sub,RP.eval_mul,RP.eval_add,RP.eval_con,RP.eval_r2,
    RP.eval_square,lam_eq t L,Price.bound]
  push_cast;ring

theorem ramp_eq (z : ℕ) (r : ℝ) : (shortG z).atR r = (Coeff.shortG z).v r := by
  unfold shortG Coeff.shortG
  split
  · simp [Jet.constant]
  rw [RP.eval_square]
  norm_num [ramp,RP.atR,Coeff.sq,Coeff.pad,Coeff.minus,
    Jet.scale,Jet.constant,Jet.mul,Jet.add,Jet.linear]
  ring

theorem adj_eq (z : ℕ) (r : ℝ) : (t.adj L z).atR r = P16.S*((t.c L).adjust z).v r := by
  by_cases e : z=2
  · subst z
    rw [adj,if_pos rfl,RP.eval_half,RP.eval_sub,RP.eval_mul,inter_eq,slope_eq,bound_eq t L,
      ((t.c L).long_values r).1]
    ring
  rw [adj,if_neg e,RP.eval_half,RP.eval_mul,RP.eval_mul,RP.eval_con,ramp_eq,Coeff.adjust,if_neg e]
  norm_num [tau,RP.atR,Jet.scale,Jet.mul,Jet.add,Jet.constant,Jet.square]
  change _ = P16.S*((((t.inputs.k:ℝ)/P16.S)/2)*_)
  norm_num [P16.S];ring

theorem B_eq (z : ℕ) (r : ℝ) : (t.B L z).atR r = P16.S*((t.c L).β z).v r := by
  by_cases e : z=2
  · subst z
    rw [B,if_pos rfl,RP.eval_neg,RP.eval_mul,slope_eq,lam_eq t L,((t.c L).long_values r).2.1]
    ring
  rw [B,if_neg e,RP.eval_neg,RP.eval_mul,RP.eval_con,ramp_eq,Coeff.β,if_neg e]
  change _ = P16.S*(-((t.inputs.k:ℝ)/P16.S)*_)
  norm_num [P16.S];ring

theorem M_eq (z : ℕ) (r : ℝ) : (t.M L z).atR r = P16.S*((t.c L).μ z).v r := by
  by_cases e : z=2
  · subst z
    simp only [M,ite_true,RP.eval_half,RP.eval_add,RP.eval_mul,RP.eval_square,RP.eval_con,
      u_eq t,q_eq t,((t.c L).long_values r).2.2,Coeff.price,Int.cast_mul]
    change _ = P16.S*(((t.inputs.u:ℝ)/P16.S*(1-(t.c L).q r)^2 +
      2*((t.inputs.v:ℝ)/P16.S)*(t.c L).q r*(1-(t.c L).q r) +
      (t.inputs.w:ℝ)/P16.S*((t.c L).q r)^2)/2)
    norm_num [P16.S];ring
  simp [M,e,Coeff.μ,Jet.constant]

theorem A_eq (cert : verify t.h t.raw = true) (z : ℕ) (r : ℝ) :
    (t.A L z).atR r + P16.S/2*r⁻¹ = P16.S*((t.c L).φ z).v r := by
  rw [A,RP.eval_sub,RP.eval_half,adj_eq,Coeff.rem_value,Price.rem]
  change P16.S*_ - ev t.raw r / (↑(590295810358705651712:ℕ):ℝ) / 2 + _ =
    P16.S*((r⁻¹-t.p.H (1-r^2/2))/2 + _)
  rw [t.phi cert]
  norm_num [K];ring
end
end Table
end T31.Rims.Outer
