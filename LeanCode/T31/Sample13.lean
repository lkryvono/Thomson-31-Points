module
public import T31.Page13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CaseGeometry Face Fix.G13
noncomputable section

/-- A reference to a shared geometry lane and a shared projection page.
The sampling list may have repetitions and need not be sorted. -/
structure Sample where
  d : Page
  q : ℕ
  p : ℕ
  u : ℕ
  v : ℕ
  k : ℕ
  m : ℕ
  n : ℕ

namespace Sample
variable (t : Sample)

def check (y : ℕ) :=
  t.d.passes && t.d.geo t.q t.p t.u t.v && t.d.key t.k t.q y &&
  (Nat.blt t.k t.d.n && Nat.blt t.m t.d.m && Nat.blt t.n t.d.r)

structure At (s : Sector) (I J K : Branch) (X Y Z : Interval) (a b c : ℝ) : Prop where
  a0 : Track (G.node t.d.geom.N t.p) I X a
  b0 : Track (G.node t.d.geom.N t.u) J Y b
  c0 : Track (G.node t.d.geom.N t.v) K Z c
  shift : Shift I J K t.d.geom.W
  centre : Layer.Match t.d.U t.k I (s.A.const I.w)
  first : Layer.Match t.d.B t.m J (s.B.const J.w)
  second : Layer.Match t.d.C t.n K (s.C.const K.w)
  side : s.debit ≤ t.d.debit t.q + Fix.sc*(I.tr.v a+J.tr.v b+K.tr.v c)
end Sample

def checked (samples : List Sample) (y : ℕ) := samples.all fun t => t.check y
structure Covered (samples : List Sample) (s : Sector) (z : ℕ) : Prop where
  cell : ∃ (I J K : Branch) (X Y Z : Interval),
    s.r ∈ X.pts ∧ s.u ∈ Y.pts ∧ s.v ∈ Z.pts ∧
    s.Fits I J K (slope z) ∧ 0 ≤ I.w ∧ 0 ≤ J.w ∧ 0 ≤ K.w ∧
    ∀ a, X.tip a → ∀ b, Y.tip b → ∀ c, Z.tip c → ∃ t ∈ samples, t.At s I J K X Y Z a b c

theorem lower {samples : List Sample} {s : Sector} {z y : ℕ}
    (a : checked samples y = true) (b : Covered samples s z) :
    money y ≤ s.R + slope z * s.Δ := by
  obtain ⟨I,J,K,X,Y,Z,r,u,v,e,i,j,k,c⟩ := b.cell
  apply le_of_add_le_add_right
    (a:=s.A.const I.w + s.B.const J.w + s.C.const K.w + s.debit)
  rw [← s.physical e]
  apply face_price r u v i j k
  intro w f x g y h
  obtain ⟨t,mem,data⟩ := c w f x g y h
  rw [checked,List.all_eq_true] at a
  have P := a t mem
  simp only [Sample.check,Page.geo,Bool.and_eq_true,Nat.blt_eq] at P
  obtain ⟨⟨⟨d,q,vg⟩,key⟩,⟨hk,hm⟩,hn⟩ := P
  exact ⟨_,_,_,_,_,_,data.a0,data.b0,data.c0,data.shift,vg,
    t.d.credit d hm hn hk q key data.centre data.first data.second data.side⟩
end
end T31.Words
