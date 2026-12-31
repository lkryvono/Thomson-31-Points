module
public import T31.Pure16
@[expose] public section
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace G16
namespace Speed.G
open Nat
def H : Nat := 70368744177664
def H2 : Nat := 140737488355328
def node (N i : Nat) := field N 896 i
def get (X i : Nat) := field X 96 i
structure Geometry where
  N : Nat
  W : Nat
  hints : Nat
  f : Nat
  x : Nat
  y : Nat
  z : Nat
def mask (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1
def ones (n : Nat) := Nat.div (mask (Nat.mul 96 n)) (mask 96)
def high (n : Nat) := Nat.shiftLeft (ones n) 95
def ge (n x y : Nat) := Nat.land (high n) (Nat.sub (Nat.add (high n) x) y)
def allGE (n x y : Nat) := Nat.beq (ge n x y) (high n)
def narrow (n x : Nat) := Nat.beq (Nat.land x (Nat.mul (ones n) (mask 47))) x
def strideOnes (w n : Nat) := Nat.div (mask (Nat.mul w n)) (mask w)
def replicateRows (x w n : Nat) := Nat.mul x (strideOnes (Nat.mul 96 w) n)
def line (B i : Nat) := field B 128 i
def slope (B i : Nat) := at64 (line B i) 0
def bias (B i : Nat) := at64 (line B i) 1
def env (angles B target : Nat) : Nat → Bool
 | 0 => true
 | k+1 =>
   let left := Nat.add (Nat.mul (slope B k) angles) (Nat.mul (ones 972) (Nat.mul 10000000 (bias B k)))
   allGE 972 left (Nat.mul 10000000 target) && env angles B target k
end Speed.G
namespace Fix
open Speed
def Mark.scale (p : Mark) (k : Nat) : Mark := ⟨Speed.upper k p.code,p.ok⟩
namespace G13
def point (n : Nat) := corner n
def box (n : Nat) := side (input (iv n 4))
def M (n : Nat) := input ⟨at64 n 3,Nat.add (at64 n 3) 1⟩
def Jlow (x : J) : Mark := ⟨x.i.l,x.ok⟩
def part (n : Nat) (a b c : Fix.Side) :=
  let q := b.u.a c.u
  let correction := ((a.u.s q).xp (M n)).xp (b.r.pp c.r).inv
  ((lit (at64 n 1)).sum (Jlow ((exactI (at64 n 2)).xp q))).sum (Jlow correction)
def val (n l m : Nat) :=
  let a := point n
  let b := point l
  let c := point m
  (part n a b c).sum ((part l b a c).sum (part m c a b))
def alg (x y z : Nat) (a b c : Fix.Side) :=
  let uv := b.u.a c.u
  let nn := (lit (at64 x 6)).add ((exactI (at64 x 10)).xp uv).top
  let nn := nn.add ((lit (at64 y 7)).add (lit (at64 z 7))).twice
  let nn := nn.add (((exactI (at64 x 13)).s ((coeff x 11).xp uv)).xp (b.r.pp c.r).inv).top
  let e := ((coeff y 8).xp b.r).s ((coeff z 8).xp c.r)
  nn.add (((e.a e).m (b.u.s c.u)).xp (((a.u.pp a.r).pp b.r).pp c.r).inv).top
def base (A : Fix.Side) := (A.r.pp (oneI.a A.t)).half
def qdot (A : Fix.Side) := oneI.s ((exactI (Nat.add C 7500000000)).pp A.u)
def ci (A : Fix.Side) (H : J) := ((qdot A).xp (base A).inv).a H
def other (A B D : Fix.Side) (H : J) :=
  (((dot D A B).m (ci A H)).s (A.r.pp B.t)).xp (base A).inv
def summed (A B D : Fix.Side) (H : J) :=
  let f := oneI.a A.t
  let d := (f.s B.t).s D.t
  (oneI.s (((B.t.a D.t).pp (f.a A.u)).pp (f.pp f).inv)).s (((d.xp A.r).m H).xp f.inv)
def sup (p q : Mark) : Mark := ⟨mx p.code q.code,p.ok && q.ok⟩
def over (p : Mark) (D : J) := ((exactI p.code).xp D.inv).top.enable p.ok
def weighted (a b c : Fix.Side) (G D : J) (W : Nat) :=
  let f := hi a b c G.inv
  let X := (own a f).mag
  let Y := (other a b c f).mag
  let Z := (other a c b f).mag
  let Q := (summed a b c f).top
  let m := (Q.scale (at64 W 0)).add (((X.add (Y.add Z)).scale (at64 W 1)).add
    ((sup X (sup Y Z)).scale (at64 W 2)))
  over m D
def span (n : Nat) :=
  mx (Nat.sub (at64 n 0) (iv n 4).l) (Nat.sub (iv n 4).h (at64 n 0))
def err (p h : Nat) := above (Nat.mul (Nat.sub p C) (Nat.mul h h)) 800000000000000000000
def loss (n : Nat) (p : Mark) := err p.code (span n)
def denom (l u : Nat) := input ⟨C+l,C+(u+1)⟩
def curve (x y z : Nat) (G D : J) (W : Nat) : Mark :=
  (alg x y z (box x) (box y) (box z)).add (weighted (box x) (box y) (box z) G D W)
def total (x y z : Nat) (G D : J) (W : Nat) :=
  loss x (curve x y z G D W) + (loss y (curve y z x G D W) + loss z (curve z x y G D W))
structure Row where
  f : Nat
  x : Nat
  y : Nat
  z : Nat
namespace Row
variable (p : Row)
def check (x y z d u l : Nat) :=
  let a := point x
  let b := point y
  let c := point z
  let g := gram a b c
  let t := val x y z
  (g.ok && roots g.i d u && Nat.blt 0 d) &&
  (t.ok && Nat.ble (Nat.add (Nat.sub C G.H) (Nat.add l p.f)) t.code) &&
  (acode a b c d u p.x && acode b a c d u p.y && acode c a b d u p.z)
end Row
def verify (x y z W H : Nat) (p : Row) :=
  let d := at64 H 2
  let u := at64 H 3
  let g := grams (box x) (box y) (box z)
  let D := denom d u
  (g.ok && roots g.i d u) &&
  ((curve x y z g D W).ok && (curve y z x g D W).ok && (curve z x y g D W).ok) &&
  p.check x y z (at64 H 0) (at64 H 1) (total x y z g D W)
def row (v : G.Geometry) (i : Nat) : Row := ⟨G.get v.f i,G.get v.x i,G.get v.y i,G.get v.z i⟩
def test (v : G.Geometry) (n ix iy iz : Nat) :=
  verify (G.node v.N ix) (G.node v.N iy) (G.node v.N iz) v.W (field v.hints 256 n) (row v n)
end G13
end Fix
namespace Core
open Speed Fix Fix.G13
def wider (x m : Nat) :=
  Nat.ble (at64 m 4) (at64 x 4) && Nat.ble (at64 x 5) (at64 m 5) &&
  Nat.ble (at64 x 6) (at64 m 6) && Nat.ble (at64 x 7) (at64 m 7) &&
  Nat.ble (at64 m 8) (at64 x 8) && Nat.ble (at64 x 9) (at64 m 9) &&
  Nat.ble (at64 x 10) (at64 m 10) && Nat.ble (at64 m 11) (at64 x 11) &&
  Nat.ble (at64 x 12) (at64 m 12) && Nat.ble (at64 x 13) (at64 m 13)
def guard (x y z W H P : Nat) :=
  let g := grams (box x) (box y) (box z)
  let D := G13.denom (at64 H 0) (at64 H 1)
  let test := fun (l : Mark) j => l.ok && Nat.beq l.code (at64 P j)
  g.ok && roots g.i (at64 H 0) (at64 H 1) &&
    test (curve x y z g D W) 0 && test (curve y z x g D W) 1 && test (curve z x y g D W) 2
def sumLoss (x y z P : Nat) :=
  err (at64 P 0) (span x) + (err (at64 P 1) (span y) + err (at64 P 2) (span z))
structure Roof where
  geom : G.Geometry
  P : Nat
  n : Nat
  size : Nat
  cells : Nat → Nat
  slot : Nat → Nat
  first : Nat → Nat
  next : Nat → Nat
  last : Nat → Nat
namespace Roof
variable (r : Roof)
def top (a : Nat) := G.node r.P (a/3)
def knot (a : Nat) := G.node r.geom.N a
def axes := Lanes.every (fun a => wider (r.knot a) (r.top a)) r.n
def arg (q j : Nat) := G.node r.P (field q 8 j)
def roof (i : Nat) :=
  let q := r.cells i
  guard (r.arg q 0) (r.arg q 1) (r.arg q 2) r.geom.W (q >>> 24) (q >>> 152)
def prepared := r.axes && Lanes.every r.roof r.size
def agrees (q j a : Nat) := Nat.blt a r.n && Nat.beq (a/3) (field q 8 j)
def value (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive:=fun _ => Bool) (f 0) (fun k _ => f (Nat.succ k)) n
def fast (t : Nat) :=
  value t fun t =>
  value (r.slot t) fun i =>
  value (r.first t) fun a =>
  value (r.next t) fun b =>
  value (r.last t) fun c =>
  value (r.knot a) fun x =>
  value (r.knot b) fun y =>
  value (r.knot c) fun z =>
  value (field r.geom.hints 256 t) fun H =>
  let p := row r.geom t
  bif Nat.beq i 65535 then verify x y z r.geom.W H p
  else value (r.cells i) fun q =>
    Nat.blt i r.size && r.agrees q 0 a && r.agrees q 1 b && r.agrees q 2 c &&
    p.check x y z (at64 H 0) (at64 H 1) (sumLoss x y z (q >>> 152))
def chunk (k n : Nat) := Lanes.every (fun i => r.fast (k+i)) n
end Roof
end Core
namespace Star
open Speed
def goodLine (B k : Nat) := Nat.blt (G.slope B k) (2^47) && Nat.blt (G.bias B k) (2^47)
def guarded (B n : Nat) := (List.range n).all (goodLine B)
structure Page where
  geom : G.Geometry
  U : Nat
  B : Nat
  C : Nat
  O : Nat
  S : Nat
  T : Nat
  L : Nat
  R : Nat
  X : Nat
  n : Nat
  m : Nat
  r : Nat
def spread (A : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => Nat.add (Nat.mul (G.get A k) (G.ones 162)) (Nat.shiftLeft (spread A k) 15552)
def fan (A : Nat) :=
  let z := A + (A <<< 15552)
  z + ((z <<< 31104) + (z <<< 62208))
def test (g : G.Geometry) (U rim L R X : Nat) : Nat → Bool
 | 0 => true
 | k+1 =>
   let block := field X 576 k
   let dest := spread block 6
   let base := Nat.add g.f (Nat.add L R)
   let left := Nat.add (Nat.mul (G.slope U k) g.x)
     (Nat.mul 10000000 (Nat.add base (Nat.mul (G.ones 972) (G.bias U k))))
   let right := Nat.mul 10000000 (Nat.add (Nat.add dest (Nat.mul G.H2 (G.ones 972))) (fan rim))
   G.narrow 6 block && G.allGE 972 left right && test g U rim L R X k
def ready (d : Page) :=
  (G.narrow 972 d.geom.f && G.narrow 972 d.geom.x && G.narrow 972 d.geom.y && G.narrow 972 d.geom.z) &&
  (G.narrow 162 d.O && G.narrow 972 d.L && G.narrow 972 d.R) &&
  (guarded d.U d.n && guarded d.B d.m && guarded d.C d.r) &&
  (G.env d.geom.y d.B d.L d.m && G.env d.geom.z d.C d.R d.r) &&
  test d.geom d.U d.O d.L d.R d.X d.n
end Star
end G16
