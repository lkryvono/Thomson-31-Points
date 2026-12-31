module
public import T31.Tags17

@[expose] public section
set_option maxRecDepth 8192
namespace T31.FP.Tags
open CaseGeometry Face P16 Finset Rims Search.P
noncomputable section

variable {Y : Config} {A : Faceted Y} {d : Tags} {f : Fold}
variable {u : Label → ℕ} {i j k : Label} {cap : ℕ}

theorem charge (g : Ready31 A) (co : Coloring A (d.color u) cap)
    (h : d.check f = true) (b : ∀ i, u i<d.m) (t : A.atlas.Tri j i k) :
    d.share A u i j + d.share A u j k + d.share A u k i ≤ f.value A (d.lab u) i j k := by
  let x := A.atlas.turn j k
  let y := A.atlas.turn k i
  let w := A.atlas.turn i j
  have z := faces h (b i) (b j) (b k) (b x) (b y) (b w) (edges_of (co.legal g t))
  have a : (d.cost (u i) (u j) (u k) (u x):ℝ) + d.cost (u j) (u k) (u i) (u y) +
      d.cost (u k) (u i) (u j) (u w) ≤ 2*(f.value A (d.lab u) i j k:ℝ) := by
    exact_mod_cast z
  unfold cost at a
  push_cast at a
  unfold x y w at a
  simp only [share,c,change,mark,color,t.a.next,t.rot.rot.a.next,t.rot.a.next]
  linarith only [a]

def credit (A : Faceted Y) (d : Tags) (f : Fold) (u : Label → ℕ) (i : Label) :=
  (f.Q (d.lab u i):ℝ) + ∑ j ∈ A.neighbors i, d.bare A u i j

theorem upper (g : Ready31 A) (b : Bounds31 Y) (co : Coloring A (d.color u) cap)
    (hf : f.Valid) (h : d.check f = true) (l : ∀ i, u i<d.m) :
    ∑ i, d.credit A f u i ≤ S*(energy Y-V) := by
  have e := Fold.fan g b hf (labels h l) (d.share A u) (fun _ _ _ t _ => charge g co h l t)
  rw [flow g h l] at e
  simp only [credit,sum_add_distrib]
  exact e

/-- Each star can choose its own maximizing tag, since neighbors occur
in bare only via their colors. This is the word score for a proposed tag. -/
def star (A : Faceted Y) (d : Tags) (f : Fold) (col : Label → ℕ) (i : Label) (m : ℕ) :=
  f.Q (d.L m) + ∑ j ∈ A.neighbors i, (d.C m (col j) (col (A.atlas.turn j i)) +
    d.D m (col j) (col (A.atlas.turn j i)) (col (A.atlas.turn i j)))

theorem score (A : Faceted Y) (d : Tags) (f : Fold) (u : Label → ℕ) (i : Label) :
    (d.star A f (d.color u) i (u i):ℝ) = d.credit A f u i := by
  simp only [star,credit,bare,c,mark,lab,Int.cast_add,Int.cast_sum]

structure Lane (A : Faceted Y) (allows : PartialKey) (price : Entry) (lane : ℕ)
    extends Words.LaneBudget allows price lane where
  d : Tags
  f : Fold
  col : Label → ℕ
  cap : ℕ
  co : Coloring A col cap
  low : Label → ℝ
  valid : f.Valid
  tags : d.check f = true
  rows : ∀ i, ∃ t<d.m, d.H t=col i ∧ 10*(p i:ℝ)+low i ≤ d.star A f col i t
  budget : 0 ≤ (∑ i, low i) + 10*(B:ℝ)

theorem price_ok {allows : PartialKey} {price : Entry} (g : Ready31 A) (b : Bounds31 Y)
    (hy : minimizes Y) (cert : ∀ lane, lane<4 → Nonempty (Lane A allows price lane)) :
    PriceOK allows price := by
  apply Words.prices
  intro lane hl
  obtain ⟨a⟩ := cert lane hl
  choose L small hv z using a.rows
  have e : a.d.color L = a.col := funext hv
  have top := upper (u:=L) g b (e.symm ▸ a.co : Coloring A (a.d.color L) a.cap) a.valid a.tags small
  have full : Words.payable a.p a.low (a.d.credit A a.f L) := by
    intro i
    rw [← score,e]; exact z i
  have y : energy Y ≤ V := (Orbit.minimum_ceiling hy).le
  have bound : 0 + ∑ i, a.d.credit A a.f L i ≤ 0 := by
    rw [zero_add]
    exact top.trans (mul_nonpos_of_nonneg_of_nonpos P16.pos.le (sub_nonpos.mpr y))
  exact ⟨a.toLaneBudget,Words.budget full bound (by rw [zero_add];exact a.budget)⟩
end
end T31.FP.Tags
