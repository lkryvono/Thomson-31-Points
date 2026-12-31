module
public import T31.R6.Fit

@[expose] public section
namespace T31.Rims
open Wide Face
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
deriving instance DecidableEq for Vec.Aff, Fans
namespace Plan
variable (D : Plan)
def num (x : ℕ) : ℤ := x - (Speed.C:ℤ)
def rule (a : ℕ) : Bool :=
  let p := D.p.book
  (p.labels a).all (fun l =>
    decide (0 ≤ p.W l ∧ p.W l ≤ Vec.weightBound ∧ 0 ≤ p.Q l ∧ p.Q l ≤ Vec.weightBound ∧
      num D.mid - num D.dev ≤ p.W l ∧ p.W l ≤ num D.mid + num D.dev) &&
    (Fan.ids.any fun k => Nat.beq (Fan.select (p.labels a) k) l) &&
    all5 fun b => all5 fun c => Nat.beq (p.cv l b c) (p.cv l c b)) &&
  Fan.ids.all fun k => (p.labels a).contains (Fan.select (p.labels a) k)
def audit : Bool :=
  (decide (0 ≤ num D.mid ∧ 0 ≤ num D.dev) && all5 D.rule) &&
   (all5 fun a => all5 fun b => all5 fun c => all5 fun x =>
     decide (D.p.price ⟨a,b,c⟩ x = D.p.price ⟨a,c,b⟩ x))

noncomputable section
theorem numeral (n : ℕ) : dec (num n) = Fix.v n := by
  norm_num [dec,num,Fix.v,Fix.sc,P16.S]
structure Ready : Prop where
  raw : Outer.verify D.t.h D.t.raw = true
  cache : D.w = Fast.fans D.p
  labels : Fan.Labels D.p.book
  mid : 0 ≤ Fix.v D.mid
  dev : 0 ≤ Fix.v D.dev
  spread : ∀ s, s.Valid D.p → ∀ z, |(D.axis s z).w - Fix.v D.mid| ≤ Fix.v D.dev
  flip : ∀ a b c x, a<5 → b<5 → c<5 → x<5 → D.p.price ⟨a,b,c⟩ x = D.p.price ⟨a,c,b⟩ x
  sym : ∀ a b c l, a<5 → b<5 → c<5 → l ∈ D.p.book.labels a →
    D.p.book.plane.C l b c = D.p.book.plane.C l c b

theorem ready (raw : Outer.verify D.t.h D.t.raw = true) (cache : D.w = Fast.fans D.p)
    (test : D.audit = true) : D.Ready := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨m,e⟩,sel⟩,sy⟩ := test
  have lab (a : ℕ) (ha : a<5) := all5_get sel ha
  simp only [rule,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.any_eq_true,
    Nat.beq_eq,List.contains_iff_mem] at lab
  refine ⟨raw,cache,⟨fun a ha => (lab a ha).2,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro a ha l hl
    exact ((lab a ha).1 l hl).1.2
  · intro a ha l hl
    obtain ⟨u,v,w,y,_⟩ := ((lab a ha).1 l hl).1.1
    exact ⟨u,v,w,y⟩
  · rw [← numeral];exact div_nonneg (Int.cast_nonneg m) P16.pos.le
  · rw [← numeral];exact div_nonneg (Int.cast_nonneg e) P16.pos.le
  · intro s h z
    obtain ⟨_,_,_,_,p,q⟩ := ((lab s.a h.1.1).1 _ h.2.2.2.2.2.2.2.1).1.1
    change |(D.p.book.W s.l:ℝ)/P16.S - _| ≤ _
    rw [← numeral,← numeral,dec,dec,← sub_div,abs_div,abs_of_pos P16.pos]
    apply div_le_div_of_nonneg_right _ P16.pos.le
    rw [abs_le]
    exact_mod_cast (show -num D.dev ≤ D.p.book.W s.l - num D.mid ∧
      D.p.book.W s.l - num D.mid ≤ num D.dev by omega)
  · intro a b c x ha hb hc hx
    exact of_decide_eq_true (all5_get (all5_get (all5_get (all5_get sy ha) hb) hc) hx)
  · intro a b c l ha hb hc hl
    have q := Nat.beq_eq.mp (all5_get (all5_get ((lab a ha).1 l hl).2 hb) hc)
    simp only [Book.plane,q]
end
end Plan
end T31.Rims
