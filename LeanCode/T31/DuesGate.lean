module
public import T31.TurnRay
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane G16.Bridge G16.Production T31 T31.Axes T31.Rims T31.Words
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
/-- Each column stores a certified upper bound for tax minus twice
the signed radial fee. The index skips the zero-width interval. -/
structure Limiter where
  gap : Nat
  due : Nat → Nat
def Limiter.tax (d : Limiter) (i o x : Nat) : Int :=
  (G16.Speed.field (d.due (Nat.add (Nat.mul i 5) o)) 32 x:Int)-1073741824
def Limiter.number (d : Limiter) (j : Nat) (side : Bool) :=
  Nat.add (Nat.mul 2 (bif Nat.blt j d.gap then j else Nat.sub j 1)) (bif side then 1 else 0)

def samePoly (x y : RP) := Nat.beq x.den y.den && decide (x.n=y.n)
def samePiece (x : Piece) (a : Axis) (j : Nat) :=
  Nat.beq x.l (a.band j).l && Nat.beq x.u (a.band j).u && Nat.beq x.z (a.band j).z &&
  match x.q with | .one => true | .two _ _ _ => false
def limb (h : Hue) (i o : Nat) :=
  !(Nat.beq h.size 5 && Nat.beq i 4 && Nat.beq o 4)
def certify (d : Limiter) (a : Axis) (h : Hue) (j : Nat) (side : Bool)
    (r : Register) (i o : Nat) :=
  bif limb h i o then
    let u := h.poly i o (a.upper j)
    let m := d.tax i o (Axis.tip j side)
    r.shelf.polys.any (samePoly u) &&
      r.dues.any (fun k => decide (k.2=m) && samePoly u k.1)
  else true
def register (d : Limiter) (a : Axis) (h : Hue) (s : Pane.Sheet) (b : Radials)
    (j : Nat) (side : Bool) :=
  match b.reg[d.number j side]? with
  | none => false
  | some r =>
    samePiece r.shelf.band a j && (r.shelf.side == side) &&
      Nat.beq r.shelf.point (_root_.Speed.G.node s.grid.N (Axis.tip j side)) &&
      Lanes.every (fun i => Lanes.every (certify d a h j side r i) h.size) h.size
def registerPair (d : Limiter) (a : Axis) (h : Hue) (s : Pane.Sheet) (b : Radials)
    (j : Nat) :=
  bif a.active j then
    register d a h s b j false && register d a h s b j true
  else true
def Equipped (d : Limiter) (a : Axis) (h : Hue) (s : Pane.Sheet) (b : Radials) :=
  Scope (registerPair d a h s b) 0 (s.grid.n-1)

def fair (h : Hue) (i j k o : Nat) :=
  decide (h.size=5 →
    (if i=4 then 1 else 0) + (if j=4 then 1 else 0) +
    (if k=4 then 1 else 0) + (if o=4 then 1 else 0) ≤ 1 ∧
    ((i=0 ∨ o=0) → j≠0 ∧ k≠0) ∧ (j=0 → k≠0))

def permitted (d : Limiter) (h : Hue) (i j k o x y : Nat) :=
  decide (h.tax i j k o-2*amount y≤d.tax i o x)
def identical (c : Colour) (Y y : Nat) :=
  Nat.beq (G16.Speed.field (Nat.shiftRight Y (Nat.mul 576 c.start)) (Nat.mul 576 c.n) 0)
    (_root_.Speed.G.replicateRows y 6 c.n)
def flankTest (d : Limiter) (h : Hue) (c : Colour) (Y : Nat → Nat → Nat) (i j k x o : Nat) :=
  bif fair h i j k o then
    let U := Y x o
    let y := _root_.Speed.G.get U (Nat.mul 6 c.start)
    permitted d h i j k o x y && identical c U y
  else true
def rimPay (c : Colour) (x : Nat) :=
  bif Nat.blt x 162 then _root_.Speed.G.get c.O0 x
  else _root_.Speed.G.get c.O1 (Nat.sub x 162)
def rimTest (d : Limiter) (h : Hue) (c : Colour) (i j k x o : Nat) :=
  bif fair h i j k o then permitted d h i j k o x (rimPay c x) else true
def legs (d : Limiter) (h : Hue) (p : Planes) (s : Pane.Sheet) (t : Till)
    (i j k x : Nat) :=
  let c := s.colour (p.idx i j k)
  Lanes.every (rimTest d h c i j k x) h.size &&
  Lanes.every (flankTest d h c t.right j i k x) h.size &&
  Lanes.every (flankTest d h c t.left k i j x) h.size
def allLegs (d : Limiter) (h : Hue) (p : Planes) (s : Pane.Sheet) (t : Till)
    (i j k : Nat) :=
  bif used p s i j k then Lanes.every (legs d h p s t i j k) s.grid.n else true
def ChargedTips (d : Limiter) (h : Hue) (p : Planes) (s : Pane.Sheet) (t : Till) :=
  Scope (many h.size (allLegs d h p s t)) 0 h.size
end G16.Zone
end
