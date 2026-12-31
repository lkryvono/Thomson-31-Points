module
public import T31.Layer13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CAP Lanes Fix.G13
open Face (Price Branch Interval Jet)
noncomputable section

def α (r u v : ℝ) := CaseGeometry.angle (Jet.dot.v r) (Jet.dot.v u) (Jet.dot.v v)
structure Charge where
  w : ℝ
  mean : ℝ
  c : ℝ
  t : ℝ
  debit : ℝ

def Charge.bill (a : Charge) (r u v : ℝ) :=
  a.c+a.debit-Fix.sc*(a.w*(α r u v-a.mean)+a.t)
def Charge.const (a : Charge) (w : ℝ) := a.c+Fix.sc*w*a.mean

structure Sector where
  p : Price
  r : ℝ
  u : ℝ
  v : ℝ
  A : Charge
  B : Charge
  C : Charge

namespace Sector
variable (s : Sector)
def R := Fix.sc*s.p.F s.r s.u s.v - s.A.bill s.r s.u s.v - s.B.bill s.u s.v s.r - s.C.bill s.v s.r s.u
def Δ := 10000000*(α s.r s.u s.v-s.A.mean)
def debit := s.A.debit+s.B.debit+s.C.debit
structure Fits (I J K : Branch) (w : ℝ) : Prop where
  a : I.Matches s.p s.r
  b : J.Matches s.p s.u
  c : K.Matches s.p s.v
  ta : I.tr.v s.r = s.A.t
  tb : J.tr.v s.u = s.B.t
  tc : K.tr.v s.v = s.C.t
  wa : I.w = s.A.w+w/1000
  wb : J.w = s.B.w
  wc : K.w = s.C.w

theorem physical {I J K : Branch} {w : ℝ} (h : s.Fits I J K w) :
    Fix.sc*Branch.value I J K s.r s.u s.v =
      s.R + w*s.Δ + (s.A.const I.w + s.B.const J.w + s.C.const K.w + s.debit) := by
  rw [Branch.physical h.a h.b h.c,h.ta,h.tb,h.tc,h.wa,h.wb,h.wc]
  unfold R Δ Charge.bill Charge.const debit α Fix.sc
  ring
end Sector

namespace Layer
variable (d : Layer)
def geometry := (List.range 972).all (useNode d.geom)

/-- A single cell of one layer, after the two spokes have been ordered.
Indices for transfer coefficients are bound at all eight corners. -/
structure Cell (s : Sector) (k W : ℕ) (I J K : Branch) (X Y Z : Interval) : Prop where
  spans : s.r ∈ X.pts ∧ s.u ∈ Y.pts ∧ s.v ∈ Z.pts
  legal : s.Fits I J K (slope (at64 W k))
  signs : 0 ≤ I.w ∧ 0 ≤ J.w ∧ 0 ≤ K.w
  shifts : Shift I J K d.geom.W
  centre : Match d.U k I (s.A.const I.w)
  labels : ∃ m<3, ∃ n<3, Match d.B m J (s.B.const J.w) ∧ Match d.B n K (s.C.const K.w)
  corners : ∀ a, X.tip a → ∀ b, Y.tip b → ∀ c, Z.tip c → ∃ q<972,
    Track (G.node d.geom.N (q%162)) I X a ∧
    Track (G.node d.geom.N (G.jOf (q/162))) J Y b ∧
    Track (G.node d.geom.N (G.kOf (q/162))) K Z c ∧
    s.debit ≤ d.atSide q + Fix.sc*(I.tr.v a+J.tr.v b+K.tr.v c)

def uses (s : Sector) (W : ℕ) :=
  ∀ k<7, ∃ I J K X Y Z, d.Cell s k W I J K X Y Z

theorem law {s : Sector} {W : ℕ} (a : d.passes = true) (b : d.geometry = true)
    (c : d.uses s W) : Raw d.T W 36 36 s.R s.Δ := by
  intro k hk
  obtain ⟨I,J,K,X,Y,Z,h⟩ := c k hk
  obtain ⟨m,hm,n,hn,y,z⟩ := h.labels
  obtain ⟨i,j,l⟩ := h.signs
  obtain ⟨r,u,v⟩ := h.spans
  apply le_of_add_le_add_right
    (a:=s.A.const I.w + s.B.const J.w + s.C.const K.w + s.debit)
  rw [← s.physical h.legal]
  apply face_price r u v i j l
  intro d1 x d2 t d3 f
  obtain ⟨q,hq,p1,p2,p3,e⟩ := h.corners d1 x d2 t d3 f
  rw [geometry,List.all_eq_true] at b
  exact ⟨_,_,_,_,_,_,p1,p2,p3,h.shifts,b q (List.mem_range.mpr hq),d.credit a hm hn hk hq h.centre y z e⟩

end Layer
end
end T31.Words
