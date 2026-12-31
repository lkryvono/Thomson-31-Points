module
public import T31.Core.Charge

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
structure EP where
  (ss js vs : Nat)
-- All signed endpoints in this module carry the offset 2^192.
noncomputable def big : Nat := Nat.shiftLeft 1 192
noncomputable def unb (x : Nat) := big +! x -! U
noncomputable def neg (x : Nat) := 2 *! big -! x
noncomputable def sub (x y : Nat) := big +! x -! y
noncomputable def plus (x y : Nat) := x +! y -! big
structure I where
  (l h : Nat)
structure J where
  (x v k : I)
structure Exp where
  (B w C a b z : J)
noncomputable def negI (a : I) := I.mk (neg a.h) (neg a.l)
noncomputable def addI (a b : I) := I.mk (plus a.l b.l) (plus a.h b.h)
noncomputable def pd (x y : Nat) := x *! y +! big *! big +! big *! unit -! big *! (x +! y)
noncomputable def minN (x y : Nat) := x -! (x -! y)
noncomputable def mulI (a b : I) :=
  I.mk ((minN (pd a.l (bif big ≤! a.l then b.l else b.h)) (pd a.h (bif big ≤! a.h then b.l else b.h))) /! unit)
    ((maxN (pd a.l (bif big ≤! a.l then b.h else b.l)) (pd a.h (bif big ≤! a.h then b.h else b.l)) +! 99999999999) /! unit)
noncomputable def divI (a : I) := I.mk ((a.l +! big) /! 2) ((a.h +! big +! 1) /! 2)
noncomputable def iod (a : I) := addI a a
noncomputable def sgI (b : Bool) (x : I) := bif b then negI x else x
noncomputable def addJ (a b : J) := J.mk (addI a.x b.x) (addI a.v b.v) (addI a.k b.k)
noncomputable def sgJ (b : Bool) (x : J) := J.mk (sgI b x.x) (sgI b x.v) (sgI b x.k)
noncomputable def dbl (x : J) := addJ x x
noncomputable def halve (x : J) := J.mk (divI x.x) (divI x.v) (divI x.k)
noncomputable def mulJ (a b : J) := J.mk (mulI a.x b.x) (addI (mulI a.v b.x) (mulI a.x b.v))
  (addI (addI (mulI a.k b.x) (mulI (iod a.v) b.v)) (mulI a.x b.k))
noncomputable def fixed (x : Nat) := J.mk ⟨big +! x,big +! x⟩ ⟨big,big⟩ ⟨big,big⟩
noncomputable def fromTab (tab i : Nat) := I.mk (unb (at56 tab i)) (unb (at56 tab (i +! 1)))
noncomputable def jet (tab i : Nat) := J.mk (fromTab tab i) (fromTab tab (i +! 2)) (fromTab tab (i +! 4))
-- Left and right endpoint values and derivative of a linear interpolant.
noncomputable def linear (l r x y a b : Nat) :=
  let n := r -! l
  let p := a *! (r -! x) +! b *! (x -! l)
  let q := a *! (r -! y) +! b *! (y -! l)
  let w := big *! n +! b *! unit -! a *! unit
  J.mk ⟨minN p q /! n,(maxN p q +! n -! 1) /! n⟩ ⟨w /! n,(w +! n -! 1) /! n⟩ ⟨big,big⟩
noncomputable def linked (d : Data) (e : Nat) := role d (opp d e) =! e +! 128
noncomputable def getE (d : Data) (dr l x y tab : Nat) : Exp :=
  let e := dr /! 2
  let i := d.k *! e +! l
  let b := Nat.testBit dr 0
  let line := linear (at40 d.kn l) (at40 d.kn (l +! 1)) x y
  let bv := fun u => big +! (at56 d.B u) -! pad
  let B := sgJ b (line (bv i) (bv (i +! 1)))
  let pos := fun t h => line (big +! (at40 t h)) (big +! (at40 t (h +! 1)))
  let w := pos d.w i
  let nul := fixed 0
  bif linked d e then
    let m := pos d.m i
    let A := pos d.A (opp d e *! d.k +! l)
    let target := fun j =>
      let sb := fun h => big +! (atN d.sb 48 ((e *! 3 +! j) *! d.k +! h)) -! 1099511627776
      line (sb l) (sb (l +! 1))
    let a := target 0
    let v := target 1
    let z := target 2
    let ri := jet tab 0
    let den := jet tab 6
    let mag := addJ (fixed 400000000000) (addJ (addJ (mulJ a a) (mulJ v v)) (mulJ z z))
    let C := halve (addJ A (sgJ true (mulJ m mag)))
    let u0 := mulJ (dbl (mulJ m a)) den
    let u1 := mulJ (sgJ b (dbl (mulJ m v))) ri
    let W := mulJ (mulJ (sgJ b (dbl (dbl (mulJ m z)))) ri) den
    ⟨B,w,C,addJ u0 (sgJ true u1),addJ u0 u1,W⟩
  else ⟨B,w,nul,nul,nul,nul⟩
noncomputable def coeff (d : Data) (dr : Nat) :=
  let e := dr /! 2
  let q := pid (field d e 0) (field d e 1)
  sigma (fun i => Nat.shiftLeft (em d q i) (104 *! i)) 7 +!
    sigma (fun i => Nat.shiftLeft (at40 d.tail i) (104 *! (i +! 7))) 17
noncomputable def harmonic (coef g : Nat) :=
  let y := atN (coef *! Nat.shiftRight g 752 +! Nat.shiftLeft 1 2391 +! Nat.shiftLeft 1 2495) 104 23
  (big *! unit +! y +! 99999999999 -! L) /! unit
noncomputable def slab (d : Data) (dr coef l g r cert : Nat) :=
  let a := at40 g 0
  let t := getE d dr l a r (Nat.shiftRight g 80)
  let u := divI t.w.x
  let mr := addI (iod u) (mulI ⟨big +! 4 *! a,big +! 4 *! r⟩ (divI t.w.v))
  let K := (at40 g 1) +! harmonic coef g
  let ok := fun i v => v ≤! unb (atN cert 64 i)
  ok 0 mr.h && ok 1 t.C.k.h && ok 2 t.a.k.h && ok 3 t.b.k.h && ok 4 t.z.k.h && ok 5 K &&
  ok 6 (neg t.z.x.l) && ok 7 t.z.x.h && ok 8 (neg t.z.v.l) && ok 9 t.z.v.h &&
  ok 10 (neg t.a.x.l) && ok 11 (neg t.b.x.l)
noncomputable def node (d : Data) (dr coef l g cert : Nat) :=
  let a := at40 g 0
  let t := getE d dr l a a (Nat.shiftRight g 80)
  let y := (at40 g 1) +! t.B.x.l +! t.C.x.l -! harmonic coef g
  (unb (at56 cert 0) ≤! y) && (big +! (at56 cert 1) ≤! t.w.x.l) && (t.w.x.h ≤! big +! (at56 cert 2)) &&
    (unb (at56 cert 3) ≤! t.a.x.l) && (unb (at56 cert 4) ≤! t.b.x.l) && (unb (at56 cert 5) ≤! t.z.x.l)
noncomputable def deltaJ (a b : J) := addI a.v (negI b.v)
noncomputable def spike (d : Data) (dr l g cert : Nat) :=
  let a := at40 g 0
  let t := getE d dr l a a (Nat.shiftRight g 80)
  let s := getE d dr (l -! 1) a a (Nat.shiftRight g 80)
  let v := addI (deltaJ t.C s.C) (deltaJ t.B s.B)
  let w := deltaJ s.w t.w
  let ok := fun i x => x ≤! unb (at56 cert i)
  ok 0 v.h && (unb (at56 cert 1) ≤! w.l) && ok 2 w.h && ok 3 (deltaJ t.a s.a).h &&
    ok 4 (deltaJ t.b s.b).h && ok 5 (deltaJ t.z s.z).h
end Cert
