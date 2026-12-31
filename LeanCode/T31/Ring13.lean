module
public import T31.Path13
public import T31.Hull13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CaseGeometry Face Finset Rims Search.P
noncomputable section

/-- Fixed first spoke and arbitrary necklaces. Every attempt has its
own slope, and separate cost matrices at the successive sectors. -/
structure Ring where
  n : ℕ
  M : ℕ → ℕ → ℕ
  V : ℕ
  Z : ℕ → ℕ
  opts : ℕ → Path.Choices
  bare : ℤ
  low : ℤ
  v : ℕ

namespace Ring
variable (d : Ring)

def fits (b : ℕ) (p : ℕ × ℕ) := (List.range (d.n+2)).all fun i => G.narrow 2304 (d.M p.1 i)
def check :=
  Path.cyclic d.M d.n d.V d.opts &&
  (List.range 48).all (fun b => (d.opts b).all (d.fits b)) &&
  decide (10*(d.v:ℤ)+d.low ≤ d.bare + (d.V:ℤ) - G.H)

variable {Y : Config} (A : Faceted Y) (P : Plan)
structure Trace (i : Label) (v : ℕ → Label) (x : ℕ → ℕ) : Prop where
  wheel : Wheel A i v
  length : Assembly.deg A i = d.n+2
  bins : ∀ j<d.n+2, x j<48
  wrap : x (d.n+2) = x 0
  bare : (d.bare:ℝ) ≤ ∑ j ∈ A.neighbors i, P.base i j
  sector : ∀ t ∈ d.opts (x 0), ∀ j<d.n+2,
    let y := v (j+1)
    price (d.M t.1 j) (x j) (x (j+1)) ≤
      P.part A i y - P.base i y + requested (d.Z t.1)*(P.face A i y).Δ/3000000

variable {A P} {i : Label} {v : ℕ → Label} {x : ℕ → ℕ}

theorem word (h : d.check = true) (g : Ready31 A) (a : d.Trace A P i v x) :
    10*(d.v:ℝ) + d.low ≤ P.bill A i := by
  simp only [check,fits,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨t,ht,c⟩ := Path.row h.1.1 a.bins a.wrap
    (fun b hb u hu j hj => small_of (h.1.2 b hb u hu j hj))
  have o := c.trans (sum_le_sum (fun j hj => a.sector _ ht _ (mem_range.mp hj)))
  let z := requested (d.Z t.1)
  have f : money d.V ≤ ∑ j ∈ A.neighbors i,
      (P.part A i j - P.base i j + z*(P.face A i j).Δ/3000000) := by
    rw [a.wheel.collect,a.length];exact o
  rw [sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,P.delta g,mul_zero,zero_div,add_zero] at f
  have b : 10*(d.v:ℝ)+d.low ≤ d.bare+(d.V:ℝ)-G.H := by exact_mod_cast h.2
  unfold money at f
  unfold Plan.bill
  linarith only [f,b,a.bare]

end Ring
end
end T31.Words
