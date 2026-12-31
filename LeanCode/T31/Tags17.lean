module
public import T31.Fan17

@[expose] public section
set_option maxRecDepth 8192
namespace T31.FP
open CaseGeometry Face P16 Finset Rims Lanes
noncomputable section

def edges (a b c x y w : ℕ) :=
  0<a+b ∧ 0<b+c ∧ 0<c+a ∧ 0<b+x ∧ 0<c+x ∧ 0<c+y ∧ 0<a+y ∧ 0<a+w ∧ 0<b+w
instance (a b c x y w : ℕ) : Decidable (edges a b c x y w) := by unfold edges;infer_instance
theorem edges_of {cap a b c x y w : ℕ} (h : Legal cap a b c x y w) :
    edges a b c x y w := ⟨h.ends.1,h.ends.2.1,h.ends.2.2,h.pairs⟩

structure Tags where
  m : ℕ
  H : ℕ → ℕ
  L : ℕ → ℕ
  C : ℕ → ℕ → ℕ → ℤ
  D : ℕ → ℕ → ℕ → ℕ → ℤ
  E : ℕ → ℕ → ℕ → ℕ → ℤ

namespace Tags
variable (d : Tags) (f : Fold)

def pair (i o : ℕ) := 6*d.L i + d.L o
def cost (i j k o : ℕ) :=
  2*d.C i (d.H j) (d.H k)+d.D j (d.H k) (d.H i) (d.H o)+
    d.D k (d.H j) (d.H o) (d.H i)+2*d.E i o j k

def test (i j k x y w : ℕ) :=
  if edges (d.H i) (d.H j) (d.H k) (d.H x) (d.H y) (d.H w) then
    decide (d.cost i j k x + d.cost j k i y + d.cost k i j w ≤
      2*(f.raw (d.pair i x) (d.pair j y) (d.pair k w)+f.add))
  else true
def check :=
  let v := List.range d.m
  v.all fun i => Nat.blt (d.L i) 6 && v.all fun j => v.all fun k => v.all fun x =>
    decide (d.E i x j k = -d.E x i k j) && v.all fun y => v.all (d.test f i j k x y)

variable {d f}
theorem faces (h : d.check f = true) {i j k x y w : ℕ} (a : i<d.m) (b : j<d.m) (c : k<d.m)
    (r : x<d.m) (s : y<d.m) (t : w<d.m)
    (e : edges (d.H i) (d.H j) (d.H k) (d.H x) (d.H y) (d.H w)) :
    d.cost i j k x + d.cost j k i y + d.cost k i j w ≤
      2*(f.raw (d.pair i x) (d.pair j y) (d.pair k w)+f.add) := by
  simp only [check,List.all_eq_true,List.mem_range,Bool.and_eq_true] at h
  have z := ((h i a).2 j b k c x r).2 y s w t
  rwa [test,if_pos e,decide_eq_true_eq] at z

variable {Y : Config} (A : Faceted Y) (d : Tags) (u : Label → ℕ)
def color (i : Label) := d.H (u i)
def lab (i : Label) := d.L (u i)
def mark (i j : Label) :=
  d.D (u i) (d.color u j) (d.color u (A.atlas.turn j i)) (d.color u (A.atlas.turn i j))
def change (i j : Label) :=
  d.E (u (A.atlas.turn j i)) (u (A.atlas.turn i j)) (u i) (u j)
def c (i j : Label) := d.C (u i) (d.color u j) (d.color u (A.atlas.turn j i))
def share (i j : Label) := ((d.c A u i j:ℝ) + ((d.mark A u i j:ℝ)+d.mark A u j i)/2 + d.change A u i j)
def bare (i j : Label) := (d.c A u i j:ℝ) + d.mark A u i j
def xchg (i j : Label) := ((d.mark A u j i:ℝ)-d.mark A u i j)/2 + d.change A u i j

variable {A d u}
theorem labels (h : d.check f = true) (b : ∀ i, u i < d.m) : ∀ i, d.lab u i<6 := by
  simp only [check,List.all_eq_true,List.mem_range,Bool.and_eq_true,Nat.blt_eq] at h
  exact fun i => (h _ (b i)).1
theorem flow (g : Ready31 A) (h : d.check f = true) (b : ∀ i, u i < d.m) :
    total A (d.share A u) = total A (d.bare A u) := by
  simp only [check,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at h
  have z : total A (d.xchg A u) = 0 := by
    apply cancel g
    intro i j _
    unfold xchg change
    rw [((h _ (b (A.atlas.turn j i))).2 _ (b i) _ (b j) _ (b (A.atlas.turn i j))).1,Int.cast_neg]
    ring
  have e : d.share A u = fun i j => d.bare A u i j + d.xchg A u i j := by
    funext i j
    unfold share bare xchg
    ring
  rw [e]
  conv_rhs => rw [← add_zero (total A _),← z]
  simp only [total,sum_add_distrib]
end Tags
end
end T31.FP
