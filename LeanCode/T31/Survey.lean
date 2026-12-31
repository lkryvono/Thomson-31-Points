module
public import T31.CardG
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
namespace Card
variable {Y : Config} {A : Faceted Y} {i j k : T31.Label} {v : ℕ → T31.Label}
    {r : Bool} (c : Card)
def prev (t : ℕ) := c.item (t+c.n-1)
def line (h : Hue) (t : ℕ) :=
  h.live c.mid (c.item t) (c.item (t+1)) c.l &&
  h.live c.mid (c.item (t+1)) (c.item t) c.l

def total (g : ℕ → ℕ) : ℕ → ℕ
| 0 => 0
| n+1 => total g n + g n
theorem totalEq (g : ℕ → ℕ) (n : ℕ) : total g n = ∑ t ∈ range n, g t := by
  induction n <;> simp only [total, *,sum_range_succ,sum_range_zero]

def pay (h : Hue) (t : ℕ) : ℤ :=
  h.cost c.l (c.item t) (c.item (t+1)) +
  h.debit c.mid (c.item t) (c.prev t) (c.item (t+1))
def check (h : Hue) (q : Orbit.Wheel) :=
  Nat.blt c.mid h.size && Nat.blt c.l 25 &&
  Nat.beq (scale h.size c.mid (total c.item c.n) (total (mark ∘ c.item) c.n)) c.l &&
  (List.range c.n).all (c.line h) &&
  Nat.beq (q.n+2) c.n && decide (q.bare ≤ Slip.sum (c.pay h) c.n)

def Position (d : Scheme) (x : Orbit.Wheel) :=
  ∀ a, ∀ t<c.n, Bid d c.mid c.l (c.prev t) (c.item t) (c.item (t+1)) (c.item (t+2))
    (x.offer a t).val
structure Explains (d : Scheme) (x : Orbit.Wheel) : Prop where
  check : c.check d.h x = true
  positions : c.Position d x

variable {c} {d : Scheme} {x : Orbit.Wheel}
theorem survey (g : c.Has A i v r) (s : c.Explains d x) :
    color A i < d.h.size ∧ tint d.h.size A i = c.l ∧
    ∀ j k, A.atlas.Tri j i k →
      d.h.live (color A i) (color A j) (color A k) c.l = true ∧
      d.h.live (color A i) (color A k) (color A j) c.l = true := by
  have hc := s.check
  simp only [check,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,List.all_eq_true,List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨m,hl⟩,eq⟩,l⟩,_⟩,_⟩ := hc
  refine ⟨g.mid ▸ m,?_,?_⟩
  · rw [tint,g.tour.nsum,g.tour.nsum]
    simp only [totalEq,g.count,Function.comp_def,← g.color,← g.mid] at eq ⊢
    exact eq
  · intro j k tri
    obtain ⟨t,ht,rfl,rfl⟩ := g.tour.locate tri
    have e := l t (g.count.symm ▸ ht)
    simp only [line,Bool.and_eq_true,g.color,g.mid] at e
    cases r
    · exact e
    · exact e.symm

theorem fitted (a : Actual A) (ds : d.Sound)
    (w : ∀ i, ∃ c v r x, Has c A i v r ∧ c.Explains d x) :
    d.Fitted A (tint d.h.size A) := by
  have small (i : T31.Label) : color A i < d.h.size := by
    obtain ⟨_,_,_,_,v,b⟩ := w i
    exact (survey v b).1
  refine ⟨a,ds,small,?_,?_⟩ <;> intro i j k tri <;>
    obtain ⟨c,_,_,_,v,b⟩ := w i <;>
    obtain ⟨_,eq,h⟩ := survey v b <;>
    have ok := b.check <;>
    simp only [check,Bool.and_eq_true,Nat.blt_eq] at ok <;>
    rw [eq] <;> refine ⟨small _,small _,small _,ok.1.1.1.1.2,?_⟩
  · exact (h _ _ tri).1
  · exact (h _ _ tri).2
end Card
end G16.Bridge
end
