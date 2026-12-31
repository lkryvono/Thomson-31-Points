module
public import T31.Hue
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
namespace Hue
variable (h : Hue)

def both (i j k o : ℕ) :=
  decide (h.debit i j k o = h.debit i j o k ∧ h.extra i j k o = h.extra j i k o ∧
    h.extra i j k o = - h.extra i j o k)

def pair (i o : ℕ) :=
  [false,true].all fun b =>
    let p := h.poly i o b
    let q := (h.poly o i b).neg
    decide (p.n = q.n ∧ p.den = q.den)

def valid :=
  (List.range h.size).all fun i => (List.range h.size).all fun j =>
    h.pair i j && ((List.range h.size).all fun k =>
      ((List.range h.size).all fun o => h.both i j k o) &&
      ((List.range 25).all fun l => decide (h.live i j k l = true → h.cost l j k = h.cost l k j)))

structure Laws : Prop where
  debit : ∀ i j k o, i<h.size → j<h.size → k<h.size → o<h.size →
    h.debit i j k o = h.debit i j o k
  extra : ∀ i j k o, i<h.size → j<h.size → k<h.size → o<h.size →
    h.extra i j k o = h.extra j i k o ∧ h.extra i j k o = - h.extra i j o k
  transfer : ∀ i o, i<h.size → o<h.size → ∀ r, h.transfer i o r = - h.transfer o i r
  cost : ∀ i j k l, h.line i j k l → h.cost l j k = h.cost l k j

theorem laws (ok : h.valid = true) : h.Laws := by
  simp only [valid,List.all_eq_true,List.mem_range,Bool.and_eq_true,both,decide_eq_true_eq] at ok
  refine ⟨fun i j k o a b c d => ((ok i a j b).2 k c |>.1 o d).1,
    fun i j k o a b c d => ((ok i a j b).2 k c |>.1 o d).2,?_,
    fun i j k l u => ((ok i u.1 j u.2.1).2 k u.2.2.1).2 l u.2.2.2.1 u.2.2.2.2⟩
  intro i o hi ho r
  have t := (ok i hi o ho).1
  unfold pair at t
  let b := decide ((852:ℝ)/1000 < r)
  have f : (h.poly i o b).n = (h.poly o i b).neg.n ∧
      (h.poly i o b).den = (h.poly o i b).neg.den :=
    of_decide_eq_true (List.all_eq_true.mp t b (by cases b <;> simp))
  have g : h.poly i o b = (h.poly o i b).neg := by
    generalize h.poly i o b = p at *
    generalize (h.poly o i b).neg = q at *
    cases p; cases q; simp_all only
  apply mul_left_cancel₀ P16.pos.ne'
  unfold transfer
  rw [mul_neg,Axes.unit_v,Axes.unit_v]
  change (h.poly i o b).atR r = -(h.poly o i b).atR r
  rw [g,RP.eval_neg]

end Hue
end G16.Bridge
end
