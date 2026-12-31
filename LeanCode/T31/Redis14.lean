module
public import T31.FP17

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Redis
open CaseGeometry Face Finset Rims Search.P
noncomputable section

def one (i j : ℕ) := if i=j then 1 else 0
def mult (c : Label → ℕ) (i : ℕ) := ∑ j, one i (c j)
structure Data where
  K : ℕ
  cap : ℕ → ℕ
  z : ℕ → ℤ
  low : ℕ → ℤ

namespace Data
variable (d : Data)

def bid (a w b c y : ℕ) :=
  a*d.K^4 + min (w+d.K*(b+d.K*(c+d.K*y))) (y+d.K*(c+d.K*(b+d.K*w)))
def Z (a w b c y : ℕ) := d.z (d.bid a w b c y)

theorem rev (a w b c y : ℕ) : d.Z a w b c y = d.Z a y c b w := by
  unfold Z bid; rw [min_comm]

def within (a b c x y w : ℕ) :=
  (List.range d.K).all fun q => Nat.ble
    (one q a+one q b+one q c+one q x+one q y+one q w) (d.cap q)
def pass (a b c x y w : ℕ) :=
  if FP.edges a b c x y w then
    if d.within a b c x y w then decide (d.Z a w b c y+d.Z b x c a w+d.Z c y a b x ≤ 0)
    else true
  else true
def check :=
  let v := List.range d.K
  v.all fun a => v.all fun b => v.all fun c => v.all fun x => v.all fun y => v.all (d.pass a b c x y)

variable {Y : Config} (A : Faceted Y) (c : Label → ℕ)
def inc (i j : Label) := d.Z (c i) (c (A.atlas.turn i j)) (c j)
    (c (A.atlas.turn j i)) (c (A.atlas.turn (A.atlas.turn j i) i))
def amt (i j : Label) := (d.inc A c i j:ℝ)
def adjust (i : Label) := ∑ j ∈ A.neighbors i, d.inc A c i j

structure Palette (cap : ℕ) : Prop where
  co : Coloring A c cap
  range : ∀ i, c i<d.K
  rare : ∀ i, mult c i ≤ d.cap i

variable {A d c} {cap : ℕ}
theorem allowed (h : d.Palette A c cap) {i j k x y w : Label} (z : [i,j,k,x,y,w].Nodup) :
    d.within (c i) (c j) (c k) (c x) (c y) (c w) = true := by
  simp only [within,List.all_eq_true,Nat.ble_eq]
  intro q _
  have s := (sum_le_sum_of_subset (f:=fun a => one q (c a))
    (subset_univ [i,j,k,x,y,w].toFinset)).trans (h.rare q)
  rw [List.sum_toFinset _ z] at s
  simpa [add_assoc] using s

theorem single (g : Ready31 A) (h : d.Palette A c cap) (z : d.check = true)
    {i j k : Label} (t : A.atlas.Tri j i k) :
    d.amt A c i j+d.amt A c j k+d.amt A c k i ≤ 0 := by
  simp only [check,List.all_eq_true,List.mem_range] at z
  have p := z _ (h.range i) _ (h.range j) _ (h.range k) _ (h.range (A.atlas.turn j k))
    _ (h.range (A.atlas.turn k i)) _ (h.range (A.atlas.turn i j))
  rw [pass,if_pos (FP.edges_of (h.co.legal g t)),if_pos (allowed h (distinct g t)),decide_eq_true_eq] at p
  simp only [amt,inc,t.a.next,t.rot.rot.a.next,t.rot.a.next]
  exact_mod_cast p

theorem total_le (g : Ready31 A) (h : d.Palette A c cap) (z : d.check = true) :
    ∑ i, d.adjust A c i ≤ 0 := by
  have e : total A (d.amt A c) ≤ 0 := by
    rw [← charge_sum g]
    apply sum_nonpos
    intro s hs
    obtain ⟨i,j,k,t,rfl⟩ := Plane.order_face g hs
    rw [at_charge g _ t hs]
    exact single g h z t
  unfold total amt at e
  unfold adjust
  exact_mod_cast e
end Data
end
end T31.Redis
