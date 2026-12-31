module
public import T31.NetGeo4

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
local infixl:65 " -: " => subI
local infixl:70 " *: " => mulI
noncomputable def quarter (x : I) := divI (divI x)
noncomputable def g1iv (a b c : SideBox) (ij : I) :=
  twice *: (b.x -: c.x) *: inverse (a.x *: a.r) *: ij
noncomputable def dotJOK (w : Nat) (cs tj tk D : I) :=
  digitsOk w 11 && digOK w 10 (big +! unit) && digOK w 9 (maxN cs.h big) && digOK w 8 (maxN cs.l big) &&
  digOK w 7 (minN cs.h big) && digOK w 6 (minN cs.l big) && digI w 4 tj && digI w 2 tk && digI w 0 D
noncomputable def dotUOK (w : Nat) (ij tj tk D : I) :=
  digitsOk w 10 && digOK w 9 (big +! unit) && digI w 7 ij && digOK w 6 (big +! unit) &&
  digI w 4 tj && digI w 2 tk && digI w 0 D
noncomputable def angDigit (w i y : Nat) := (dig w i =! y) && (diff y big ≤! 281474976710656)
noncomputable def dotAOK (w qs : Nat) (i j k : I) :=
  digitsOk w 7 && angDigit w 6 qs && angDigit w 5 i.h && angDigit w 4 i.l &&
    angDigit w 3 j.h && angDigit w 2 j.l && angDigit w 1 k.h && angDigit w 0 k.l
noncomputable def width2 (a : SideBox) :=
  let w := a.r.h -! a.r.l
  (w *! w +! 99999999999) /! unit
noncomputable def penalty (a b c : SideBox) :=
  let n := cst 800000000000 *: (uno -: ht) *: (a.x -: cof a b c) +: twice *: ht *: b.x *: c.x
  ((n.h -! big) *! width2 a +! 799999999999) /! 800000000000
noncomputable def checkQ (a b c : SideBox) (gi : I) (w : Nat) :=
  let ai := cof a b c
  let bi := inverse (a.r *: (uno -: quarter a.x))
  let b1 := uno -: quarter (a.x *: cst 300000000000)
  let pj := negI (cof c a b *: bi)
  let pk := negI (cof b c a *: bi)
  let h := a.r *: ai *: gi
  let f := b1 *: bi
  let qi := uno -: a.r *: h
  let qj := negI (a.r *: b.t *: bi) -: pj *: f -: pj *: h
  let qk := negI (a.r *: c.t *: bi) -: pk *: f -: pk *: h
  let e := inverse (uno +: a.t)
  let v := uno +: a.t -: b.t -: c.t
  let p1 := uno -: (b.t +: c.t) *: (uno +: a.t +: a.x) *: e *: e
  let q := minN (negI (v *: ai)).h (quarter (square ((uno -: b.t) *: (uno -: c.t)))).h
  let top := minN (qi +: qj +: qk).h (p1 +: a.x *: cst (q -! big) *: e *: gi).h
  dotAOK w top qi qj qk
noncomputable def axisOK (a b c : SideBox) (D gi : I) (v : Nat) :=
  let di := inverse D
  let ai := cof a b c
  let ij := inverse (b.r *: c.r)
  let cs := divI ((b.x +: c.x -: a.x) *: ij)
  let d1 := a.r *: ai *: di
  let d2 := (ai -: a.x -: a.x *: square ai *: gi) *: di
  containsI (fromTab v 0) (g1iv a b c ij) && containsI (fromTab v 2) d1 && containsI (fromTab v 4) d2 &&
  (unb (at56 v 6) =! big +! width2 a) && (unb (at56 v 7) =! D.l) && (unb (at56 v 8) =! D.h) &&
  dotUOK (atN (Nat.shiftRight v 504) 1048 0 +! bias 10) ij b.t c.t D &&
  dotJOK (Nat.shiftRight v 2288 +! bias 11) cs b.t c.t D &&
  checkQ a b c gi (atN (Nat.shiftRight v 1552) 736 0 +! bias 7)
noncomputable def cellAt (mesh : Nat → Nat) (i : Nat) :=
  sideBox (iv (at40 (mesh (atN i 12 0)) 0) (at40 (mesh (atN i 12 1)) 0))
noncomputable def boxOK (d : Data) (mesh ax : Nat → Nat) (v : Nat) :=
  every (fun i => bindN (atN v 24 i) fun p =>
    Nat.blt (atN p 12 0) (atN p 12 1) && (atN p 12 1 ≤! (d.k -! 1) *! 128)) 3 &&
  let a := cellAt mesh (atN v 24 0)
  let b := cellAt mesh (atN v 24 1)
  let c := cellAt mesh (atN v 24 2)
  let i := gram a b c
  let j := gram b c a
  let k := gram c a b
  let g := I.mk (maxN i.l (maxN j.l k.l)) (minN (big +! unit) (minN i.h (minN j.h k.h)))
  bif Nat.testBit v 72 then Nat.blt g.h big || Nat.blt (support g.h a b c) big else
  Nat.blt (big +! 100000000) g.l && g.l ≤! g.h &&
  (at56 (Nat.shiftRight v 80) 0 =! penalty a b c +! penalty b c a +! penalty c a b) &&
  bindN (Nat.shiftRight v 136) fun z => bindN (ax (atN z 16 0)) fun u =>
  let D := fromTab u 7
  let gi := inverse g
  rootOK g D && axisOK a b c D gi u && axisOK b c a D gi (ax (atN z 16 1)) && axisOK c a b D gi (ax (atN z 16 2))
end Cert
