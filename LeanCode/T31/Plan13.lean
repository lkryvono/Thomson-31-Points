module
public import T31.Mean13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open CaseGeometry Face Finset Rims Assembly
noncomputable section

/-- D is the oriented spoke credit. e includes the edge transfer minus
the transfer in the interpolated jet, in units of 10^-10. -/
structure Plan where
  p : Price
  W : Label → ℝ
  C : Fee
  D : Fee
  e : Fee
  tr : Fee
  a : Fee
  sp : Fee

namespace Plan
variable {Y : Config} (A : Faceted Y) (P : Plan)
def wire (i j : Label) := P.e i j + (P.D j i - P.D i j)/2
def corner (i j k : Label) : Charge :=
  ⟨P.W i, center A i, P.C i j, P.tr j k, P.D j k + P.wire j k + Fix.sc*P.tr j k⟩
def atTri (i j k : Label) : Sector :=
  ⟨P.p,chord Y j k,chord Y k i,chord Y i j,
    P.corner A i j k,P.corner A j k i,P.corner A k i j⟩
def face (i j : Label) := P.atTri A i j (A.atlas.turn j i)
def base (i j : Label) := P.C i j+P.D i j
def slope (i j : Label) := Fix.sc*P.W i*(tilt A i j - center A i)
def part (i j : Label) := P.base i j + P.a i j*(P.face A i j).R/3000000 + P.sp i j
def net (i j : Label) := P.part A i j + P.wire i j - P.slope A i j - P.sp i j

variable {A P} {i j k : Label}
theorem at_dev (g : Ready31 A) (P : Plan) (i j : Label) : (P.face A i j).Δ = dev A i j := by
  change 10000000*(Labels.ang (chord Y j (A.atlas.turn j i)) (chord Y (A.atlas.turn j i) i) (chord Y i j)-center A i) = _
  rw [Labels.ang_at g.geo.admiss];rfl

theorem delta (g : Ready31 A) (P : Plan) (i : Label) :
    ∑ j ∈ A.neighbors i, (P.face A i j).Δ = 0 := by
  simp_rw [at_dev g]
  exact sum_zero g i

theorem next_face (P : Plan) (t : A.atlas.Tri j i k) :
    P.face A i j = P.atTri A i j k := by rw [face,t.a.next]

theorem same (P : Plan) (t : A.atlas.Tri j i k) (ht : {i,j,k} ∈ A.tiles) :
    (P.face A j k).R = (P.face A i j).R := by
  have hh : {j,k,i} ∈ A.tiles := by rwa [show ({j,k,i}:Finset Label)={i,j,k} by ext;simp;tauto]
  have z := (Labels.physical_F P.p hh).symm.trans ((congrArg (P.p.tileValue A)
    (show ({j,k,i}:Finset Label)={i,j,k} by ext;simp;tauto)).trans (Labels.physical_F P.p ht))
  rw [P.next_face t.rot.rot,P.next_face t]
  simp only [atTri,Sector.R,z]
  ring

theorem corner_eq (g : Ready31 A) (P : Plan) (t : A.atlas.Tri j i k) :
    (P.corner A i j k).bill (chord Y j k) (chord Y k i) (chord Y i j) =
      P.C i j + P.D j k + P.wire j k - P.slope A i j := by
  unfold corner Charge.bill slope tilt
  rw [t.a.next]
  have e : α (chord Y j k) (chord Y k i) (chord Y i j) = Corners.ang Y i j k :=
    Labels.ang_at g.geo.admiss i j k
  rw [e]
  dsimp only
  ring

theorem tri (g : Ready31 A) (P : Plan) (t : A.atlas.Tri j i k) (ht : {i,j,k} ∈ A.tiles)
    (share : P.a i j+P.a j k+P.a k i=3000000) :
    P.net A i j + P.net A j k + P.net A k i = Fix.sc*P.p.tileValue A {i,j,k} := by
  have hh : {j,k,i} ∈ A.tiles := by rwa [show ({j,k,i}:Finset Label)={i,j,k} by ext;simp;tauto]
  unfold net part base
  rw [P.same t.rot.rot hh,P.same t ht]
  have pay : (P.face A i j).R = Fix.sc*P.p.tileValue A {i,j,k}
      - (P.C i j + P.D j k + P.wire j k - P.slope A i j)
      - (P.C j k + P.D k i + P.wire k i - P.slope A j k)
      - (P.C k i + P.D i j + P.wire i j - P.slope A k i) := by
    rw [P.next_face t,Labels.physical_F P.p ht]
    simp only [atTri,Sector.R,P.corner_eq g t,P.corner_eq g t.rot.rot,P.corner_eq g t.rot]
  have y := congrArg (fun w => w*(P.face A i j).R) share
  linarith only [y,pay]
end Plan
end
end T31.Words
