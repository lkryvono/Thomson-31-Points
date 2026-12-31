module
public import T31.Track13
public import T31.Sample13
public import T31.Fold17

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Axes
open Rims Outer Face Words Speed
noncomputable section

/-- One angle line. All constants are in units of one price tick. Tax
is twice the spoke credit to allow an exact average of opposite credits. -/
structure Tag where
  band : Piece
  poly : RP
  coeff : ℕ
  degree : ℕ
  cost : ℤ
  tax : ℤ

def amount (n : ℕ) := (n:ℤ)-(G.H:ℤ)
theorem amount_real (n : ℕ) : (amount n:ℝ) = Words.money n := by
  simp only [amount,Int.cast_sub,Int.cast_natCast,Words.money]

namespace Tag
variable (a : Tag)
def wt := (a.coeff:ℝ)/10000000
def branch (T : Outer.Table) (L : Radius) := (T.c L).branch a.band.z (unitJet a.poly) a.wt

def intercept (W k : ℕ) :=
  Nat.beq (G.slope W k) a.coeff && Nat.blt 0 a.degree &&
    decide ((amount (G.bias W k)+a.cost)*((a.degree:ℤ)*10000000) + (a.coeff:ℤ)*(2*FP.πup) ≤ 0)

def chargeOK (y n : ℕ) :=
  Rims.node (get n 0) ((a.poly.add a.poly).below (a.tax - 2*amount y))

structure Realizes (ch : Charge) (r extra : ℝ) : Prop where
  inRegime : Coeff.applies a.band.z r
  weight : a.wt = ch.w+extra
  deg : ch.mean = 2*Real.pi/a.degree
  base : ch.c = a.cost
  fee : (unitJet a.poly).v r = ch.t
  dual : 2*ch.debit = a.tax

variable {a} {W k y n : ℕ} {ch : Charge} {r extra : ℝ}

theorem intercept_ok (h : a.intercept W k = true) :
    Words.money (G.bias W k) + (a.cost:ℝ) + Fix.sc*a.wt*(2*Real.pi/a.degree) ≤ 0 := by
  simp only [intercept,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,decide_eq_true_eq] at h
  have p : 0 < (a.degree:ℝ) := by exact_mod_cast h.1.2
  have d : ((amount (G.bias W k):ℝ)+a.cost)*(a.degree*10000000) +
      (a.coeff:ℝ)*(2*(FP.πup:ℝ)) ≤ 0 := by exact_mod_cast h.2
  rw [amount_real] at d
  have e := mul_le_mul_of_nonneg_left FP.Fold.upper_pi (Nat.cast_nonneg (α:=ℝ) a.coeff)
  rw [← mul_div_assoc,← neg_le_neg_iff,neg_zero]
  unfold wt Fix.sc
  field_simp
  nlinarith only [d,e]

theorem matches_line (u : a.Realizes ch r extra) (h : a.intercept W k = true)
    (T : Outer.Table) (L : Radius) :
    Layer.Match W k (a.branch T L) (ch.const (a.branch T L).w) := by
  refine ⟨?_,?_⟩
  · have e := h
    simp only [intercept,Bool.and_eq_true,Nat.beq_eq] at e
    rw [e.1.1];rfl
  · have v := intercept_ok h
    change Words.money _ ≤ -(ch.c+Fix.sc*a.wt*ch.mean)
    rw [u.base,u.deg];linarith only [v]

theorem charge_ok (u : a.Realizes ch r extra) (h : a.chargeOK y n = true)
    (x : ℝ) (g : Fix.v (at64 n 0) = x) (T : Outer.Table) (L : Radius) :
    ch.debit ≤ Words.money y + Fix.sc*(a.branch T L).tr.v x := by
  have e := RP.below_ok (Rims.node_ok h)
  rw [real_get,g,RP.eval_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,amount_real] at e
  change _ ≤ _ + P16.S * (unitJet a.poly).v x
  rw [unit_v]
  linarith only [e,u.dual]

theorem nonneg (a : Tag) (T : Outer.Table) (L : Radius) : 0 ≤ (a.branch T L).w :=
  div_nonneg (Nat.cast_nonneg _) (by norm_num)
end Tag
end
end T31.Axes
