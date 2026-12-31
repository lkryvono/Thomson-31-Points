module
public import T31.R6.Patch
public import T31.Box16

@[expose] public section

namespace T31.Rims
open CaseGeometry Face Finset Assembly
noncomputable section
set_option maxHeartbeats 1500000

/-! All prices here, including the base times S, have unit 10^-10.
Q rounds UP 2πW/h, so the extra angles on high vertices need only
integer arithmetic. Unavailable angular entries can use a large negative C. -/
structure Plane where
  cap : ℕ
  fee : ℤ
  base : ℤ
  labels : ℕ → ℕ → Prop
  W : ℕ → ℤ
  Q : ℕ → ℤ
  C : ℕ → ℕ → ℕ → ℤ
  D : ℕ → ℕ → ℕ → ℕ → ℤ
  Z : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ

abbrev Tr := ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
namespace Plane
variable (P : Plane)

def sectors :=
  ∀ a b c x y w, Legal P.cap a b c x y w →
    P.Z a w b c y + P.Z b x c a w + P.Z c y a b x ≤ 0

def part (l a b c w : ℕ) := P.C l b c + P.D a b w c + P.Q l
def unitCost (l a w b c y : ℕ) := P.part l a b c w + P.Z a w b c y

/-- On spoke ab the half-share of D from the opposite direction
is a transfer. The signed transfer u includes E minus T. -/
def wire (u : Tr) (a b c w : ℕ) (r : ℝ) :=
  u a b c w r + ((P.D b a c w:ℝ) - P.D a b w c)/2

def corner (u : Tr) (l a b c w : ℕ) (r s t : ℝ) :=
  (P.part l a b c w:ℝ) + P.wire u a b c w t - P.W l * Labels.ang r s t

structure Continuous (p : Price) (u : Tr) : Prop where
  valid : p.Valid
  baseline : (P.base:ℝ) ≤ P16.S*p.base
  reverse : ∀ a b c w r, u a b c w r = -u b a w c r
  face : ∀ a b c x y w, Legal P.cap a b c x y w →
    ∀ l m n, P.labels a l → P.labels b m → P.labels c n →
    ∀ r s t, P16.Domain r s t →
    P.corner u l a b c w r s t + P.corner u m b c a x s t r +
      P.corner u n c a b y t r s ≤ P16.S*p.F r s t + P.fee

variable {Y : Config} (A : Faceted Y) (c L : Label → ℕ)
def weight (i : Label) : ℝ := P.W (L i)
def credit : Fee := fun i j =>
  P.unitCost (L i) (c i) (c (A.atlas.turn i j)) (c j)
    (c (A.atlas.turn j i)) (c (A.atlas.turn (A.atlas.turn j i) i))
def flux (u : Tr) : Fee := fun i j =>
  P.wire u (c i) (c j) (c (A.atlas.turn j i)) (c (A.atlas.turn i j)) (chord Y i j)
def incline : Corners.Cost := fun i j k => P.weight L i * Corners.ang Y i j k
def net (i : Label) := (∑ j ∈ A.neighbors i, P.credit A c L i j) - P.weight L i * (2*Real.pi)

variable {A c L P} {p : Price} {u : Tr} {i j k : Label}
theorem at_corner (g : Ready31 A) (t : A.atlas.Tri j i k)
    (P : Plane) (c L : Label → ℕ) (u : Tr) :
    P.credit A c L i j + P.flux A c u i j - P.incline (Y:=Y) L i j k =
    P.corner u (L i) (c i) (c j) (c k) (c (A.atlas.turn i j))
      (chord Y j k) (chord Y k i) (chord Y i j) +
      P.Z (c i) (c (A.atlas.turn i j)) (c j) (c k) (c (A.atlas.turn k i)) := by
  unfold credit flux incline weight corner unitCost
  rw [t.a.next,Labels.ang_at g.geo.admiss,Int.cast_add]
  ring

theorem single (g : Ready31 A) (b : Bounds31 Y) (co : Coloring A c P.cap)
    (lab : ∀ i, P.labels (c i) (L i)) (h : P.Continuous p u) (sec : P.sectors)
    (t : A.atlas.Tri j i k) (ht : {i,j,k} ∈ A.tiles) :
    charge A (P.credit A c L) {i,j,k} + charge A (P.flux A c u) {i,j,k} -
      Corners.bill (P.incline (Y:=Y) L) A {i,j,k} ≤ P16.S*p.tileValue A {i,j,k} + P.fee := by
  have sm : Corners.Symm (P.incline (Y:=Y) L) := by
    intro x y z
    unfold incline Corners.ang product
    rw [real_inner_comm (Y y) (Y z),angle_swap]
  rw [at_charge g _ t ht,at_charge g _ t ht,Corners.at_tile _ _ sm ht,Labels.physical_F p ht]
  have ok := co.legal g t
  have z : ((P.Z (c i) (c (A.atlas.turn i j)) (c j) (c k) (c (A.atlas.turn k i)):ℝ) +
    P.Z (c j) (c (A.atlas.turn j k)) (c k) (c i) (c (A.atlas.turn i j)) +
    P.Z (c k) (c (A.atlas.turn k i)) (c i) (c j) (c (A.atlas.turn j k))) ≤ 0 := by
    exact_mod_cast sec _ _ _ _ _ _ ok
  have lower := h.face _ _ _ _ _ _ ok _ _ _ (lab i) (lab j) (lab k) _ _ _ (Labels.tile_domain g.geo b ht)
  linarith only [at_corner g t P c L u,at_corner g t.rot P c L u,at_corner g t.rot.rot P c L u,z,lower]

end Plane
end
end T31.Rims
