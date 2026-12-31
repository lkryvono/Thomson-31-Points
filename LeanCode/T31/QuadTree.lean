module
public import T31.QuadCalc
public import T31.TwoChecks

/-! A common tree of radial lower bounds, then three-way splits of a product
of bands. Subdivision at an interior node is along one coordinate only. -/
@[expose] public section
namespace T31.Quad
open Two

structure Aff where
  a : Int
  b : Int

def zeroAff : Aff := ⟨0,0⟩
def negAff (t : Aff) : Aff := ⟨-t.a,-t.b⟩

def resAff {α : Type} (o : Ops α) (H : List Int) (t : Aff) :=
  o.add (residO o scale H) (o.smul (-8796093022208) (o.of [0,t.a,t.b]))

def radialOK (H : List Int) (x : Box) (t : Aff) :=
  posOn (2^1600) (2^1599) 34 (resAff (pk (2^1600)) H t) scale x.lo [x.hi]

inductive Axis where
  | endPt (a : Aff)
  | split (a : Aff) (l r : Axis)
def Axis.get : Axis → Aff
  | endPt a | split a .. => a
def Box.left (x : Box) : Box := ⟨x.lo, x.mid.lo⟩
def Box.right (x : Box) : Box := ⟨x.mid.lo, x.hi⟩
def valid (H : List Int) (x : Box) : Axis → Bool
  | .endPt a => radialOK H x a
  | .split a l r => radialOK H x a && valid H x.left l && valid H x.right r

structure Band where
  x : Box
  axis : Axis
  rim : Aff
  outer : Aff
  spokeT : Aff
  rimT : Aff

structure Role where
  turn : Aff
  credit : Aff
  extra : Int
def rail (i : Role) (t : Axis) : Rail :=
  ⟨t.get.a+i.credit.a,t.get.b+i.credit.b,i.turn.a,i.turn.b,i.extra⟩
structure Params where
  H : List Int
  q : Int
  p : Int
  nu : Int

inductive Style where
  | central | shared | free | flank | seam | outer | back
def style (n : Int) (a : Band) : Style → Role
  | .central => ⟨zeroAff,zeroAff,0⟩
  | .shared => ⟨zeroAff,negAff a.spokeT,-n⟩
  | .free => ⟨zeroAff,zeroAff,0⟩
  | .flank => ⟨zeroAff,a.spokeT,0⟩
  | .seam => ⟨a.rim,negAff a.rimT,-n⟩
  | .outer => ⟨a.outer,zeroAff,0⟩
  | .back => ⟨a.rim,a.rimT,0⟩

structure Kind where
  i : Style
  j : Style
  k : Style
  ab : Bool
  bc : Bool
  L : Int

inductive Tree where
  | low (w : Key)
  | apart
  | plane
  | r (l h : Tree)
  | u (l h : Tree)
  | v (l h : Tree)

def check (P : Params) (D : Kind) (i j k : Role) (a b c : Box) (A B C : Axis) : Tree → Bool
  | .low w => test (rail i A) (rail j B) (rail k C) P.q (pt P.p) a b c w D.L
  | .apart => (D.ab && decide (b.hi < a.lo)) || (D.bc && decide (c.hi < b.lo)) ||
    (D.ab && D.bc && decide (c.hi < a.lo))
  | .plane => decide ((plane (pt P.p) a b c).hi < 0)
  | .r l r => match A with
      | .split _ g t => check P D i j k a.left b c g B C l && check P D i j k a.right b c t B C r
      | _ => false
  | .u l r => match B with
      | .split _ g t => check P D i j k a b.left c A g C l && check P D i j k a b.right c A t C r
      | _ => false
  | .v l r => match C with
      | .split _ g t => check P D i j k a b c.left A B g l && check P D i j k a b c.right A B t r
      | _ => false

def checkBand (P : Params) (D : Kind) (a b c : Band) (t : Tree) :=
  check P D (style P.nu a D.i) (style P.nu b D.j) (style P.nu c D.k) a.x b.x c.x a.axis b.axis c.axis t

def walk {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::l, b::r => f a b && walk f l r
  | _, _ => false
end T31.Quad
