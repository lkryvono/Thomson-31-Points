module
public import T31.Edges

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Cert
local infixl:65 " +! " => Nat.add
local infixl:65 " -! " => Nat.sub
local infixl:70 " *! " => Nat.mul
local infixl:70 " /! " => Nat.div
local infixl:60 " ≤! " => Nat.ble
local infixl:60 " =! " => Nat.beq
local infixl:65 " +: " => addI
noncomputable def subI (x y : I) := addI x (negI y)
local infixl:65 " -: " => subI
local infixl:70 " *: " => mulI
noncomputable def iv (x y : Nat) := I.mk (big +! x) (big +! y)
noncomputable def cst (x : Nat) := iv x x
noncomputable def uno := cst unit
noncomputable def twice := cst (2 *! unit)
noncomputable def mag2 (x : I) := maxN (big -! x.l) (x.h -! big)
noncomputable def square (x : I) :=
  let a := (x.l -! big) +! (big -! x.h)
  let b := mag2 x
  iv (a *! a /! unit) ((b *! b +! 99999999999) /! unit)
noncomputable def inverse (x : I) := iv (unit *! unit /! (x.h -! big)) ((unit *! unit +! x.l -! big -! 1) /! (x.l -! big))
noncomputable def inverseJ (x : J) :=
  let f := inverse x.x
  let r := square f
  J.mk f (negI x.v *: r) (r *: (iod (square x.v) *: f -: x.k))
noncomputable def rootJ (x : J) (rt : I) :=
  let y := inverse (iod rt)
  let v := x.v *: y
  J.mk rt v ((x.k -: iod (square v)) *: y)
noncomputable def rootOK (src rt : I) :=
  let l := rt.l -! big
  let h := rt.h -! big
  (1 ≤! l) && (l ≤! h) && (l *! l +! big *! unit ≤! src.l *! unit) &&
    (src.h *! unit ≤! h *! h +! big *! unit)
noncomputable def containsI (outer inner : I) := outer.l ≤! inner.l && inner.h ≤! outer.h
noncomputable def containsJ (outer inner : J) :=
  containsI outer.x inner.x && containsI outer.v inner.v && containsI outer.k inner.k
noncomputable def invTable (g hi a : Nat) :=
  let r := J.mk (iv (at40 g 0) hi) uno (cst 0)
  let t := Nat.shiftRight g 80
  let x := addJ (fixed 400000000000) (sgJ true (mulJ r r))
  let rt := iv (at40 a 0) (at40 a 1)
  rootOK x.x rt && containsJ (jet t 0) (inverseJ r) && containsJ (jet t 6) (inverseJ (rootJ x rt))
noncomputable def weightTab (d : Data) (m : Nat) (mesh : Nat → Nat) :=
  bindN (atN m 12 0) fun l => bindN (atN m 12 1) fun h =>
  Nat.blt l h && h ≤! (d.k -! 1) *! 128 &&
  bindN (l /! 128 +! 1) fun a => bindN ((h -! 1) /! 128 +! 1 -! a) fun n =>
  (atN m 8 3 =! n) && (atN m 8 4 =! a) &&
  bindN (at40 (mesh l) 0) fun x => bindN (at40 (mesh h) 0) fun y =>
  every (fun i => bindN (at40 d.kn (a +! i)) fun z =>
    bindN (atN (Nat.shiftRight m 40) 1248 (n -! 1 -! i)) fun w =>
    (w ≤! unit && (z -! x) *! (y -! z) ≤! (y -! x) *! w)) n
-- Angles, at scale 10^11, with the alternating series on [0,1/2].
noncomputable def atanSum (sq : I) : Nat → I → I
  | 0,_ => iv 0 1
  | n+1,x =>
    let j := 39 -! 2 *! n
    let v := iv ((x.l -! big) /! j) ((x.h +! j -! big -! 1) /! j)
    sgI (Nat.testBit j 1) v +: atanSum sq n (x *: sq)
noncomputable def smallArg (a b : Nat) :=
  let x := iv (a *! unit /! b) ((a *! unit +! b -! 1) /! b)
  atanSum (square x) 20 x
noncomputable def halfPi := divI (iv 314159265358 314159265359)
noncomputable def quarterArg (a b : Nat) :=
  bif 2 *! a ≤! b then smallArg a b else divI halfPi -: smallArg (b -! a) (a +! b)
noncomputable def atanR (a b : Nat) :=
  bif a ≤! b then quarterArg a b else halfPi -: quarterArg b a
noncomputable def alpha (a : Nat) (D : I) :=
  (bif big ≤! a then (halfPi -: atanR (a -! big) (D.l -! big)).l
   else (halfPi +: atanR (big -! a) (D.h -! big)).l) -! big
structure SideBox where
  (r x t : I)
noncomputable def sideBox (r : I) :=
  let x := square r
  SideBox.mk r x (uno -: divI x)
noncomputable def cof (a b c : SideBox) := a.t -: b.t *: c.t
noncomputable def gram (a b c : SideBox) :=
  (uno -: square b.t) *: (uno -: square c.t) -: square (cof a b c)
noncomputable def ht := square (cst 84500000000)
noncomputable def support (d : Nat) (a b c : SideBox) :=
  (iod (iod (I.mk d d)) *: (uno -: ht) -: ht *: (a.x *: b.x *: c.x)).h
noncomputable def plane (a b c : SideBox) := divI ((b.x +: c.x -: a.x) *: inverse (b.r *: c.r))
-- Signed fields of an existing packed polynomial. Balanced conversion is checked at the top as well.
noncomputable def bias (n : Nat) := Nat.pred (Nat.shiftLeft 1 (104 *! n)) /! Nat.pred (Nat.shiftLeft 1 104) *! L
noncomputable def digitsOk (x n : Nat) := (Nat.shiftRight x (104 *! n) =! 1)
noncomputable def dig (x i : Nat) := atN x 104 i +! big -! L
noncomputable def digOK (x i y : Nat) := (dig x i =! y) && (diff y big ≤! 1099511627776)
noncomputable def digI (x i : Nat) (a : I) := digOK x i a.l && digOK x (i +! 1) a.h
noncomputable def checkAng (D : I) (a b c : SideBox) (w : Nat) :=
  let v := (plane a b c).h
  digOK w 10 (big +! unit) && digOK w 9 (minN big v) && digOK w 8 (maxN big v) &&
  digI w 6 b.t && digI w 4 c.t && digI w 2 D &&
  digOK w 1 (big -! alpha (cof a b c).h D) && digOK w 0 big
noncomputable def pointAt (mesh : Nat → Nat) (i : Nat) := sideBox (cst (at40 (mesh i) 0))
noncomputable def cornerOK (d : Data) (mesh : Nat → Nat) (v : Nat) :=
  bindN (atN v 12 0) fun i => bindN (atN v 12 1) fun j => bindN (atN v 12 2) fun k =>
  (atN v 4 9 =! 1) && (maxN i (maxN j k) ≤! (d.k -! 1) *! 128) &&
  bindN (Nat.shiftRight v 104 +! bias 33) fun w => digitsOk w 33 &&
  let a := pointAt mesh i
  let b := pointAt mesh j
  let c := pointAt mesh k
  let D := I.mk (dig w 2) (dig w 3)
  let ok := fun x y z =>
    let g := gram x y z
    rootOK g D && (support g.h x y z +! off =! big +! atN (Nat.shiftRight v 40) 64 0)
  -- The producer sorted equal chords by their original positions.
  ((i ≤! j && j ≤! k && ok a b c) || (i ≤! k && k ≤! j && ok a c b) ||
   (j ≤! i && i ≤! k && ok b a c) || (j ≤! k && k ≤! i && ok b c a) ||
   (k ≤! i && i ≤! j && ok c a b) || (k ≤! j && j ≤! i && ok c b a)) &&
  checkAng D a b c (Nat.shiftRight w 2288) && checkAng D b c a (Nat.shiftRight w 1144) && checkAng D c a b w
end Cert
