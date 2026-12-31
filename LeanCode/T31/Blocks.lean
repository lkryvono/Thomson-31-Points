module
public import T31.Edges
public import T31.Lanes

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
structure SGrid where
  o : Nat
  a : Nat → Nat
  b : Nat → Nat
  c : Nat → Nat
noncomputable def bulk : Nat := Nat.shiftLeft 1 120
noncomputable def signBit : Nat := Nat.shiftLeft 1 127
noncomputable def selectK (o x v : Nat) :=
  Nat.shiftRight (Nat.land (Nat.shiftLeft o 25) (Nat.shiftLeft o 25 -! Nat.xor x (o *! v))) 25
noncomputable def maxPacked (o x y : Nat) :=
  forceN (Nat.shiftLeft o 127) fun m =>
  forceN (Nat.shiftRight (Nat.land m (m +! x -! y)) 127) fun b =>
  Nat.lor (Nat.land x (bits b 128)) (Nat.land y (bits (o -! b) 128))
noncomputable def unbiased (o x v : Nat) := v +! (bulk -! x *! ctr) *! o
noncomputable def pmul (f : Nat → Nat) (k x b : Nat) := bif b ≤! x then f k *! (x -! b) else f (k +! 1) *! (b -! x)
noncomputable def kOwn (o : Nat) (f : Nat → Nat) (p : Nat) :=
  let x := lane p 5
  let y := lane p 0
  unbiased o (diff x U +! diff y U) (pmul f 1 x U +! pmul f 3 y U)
noncomputable def kOther (o : Nat) (f : Nat → Nat) (k hi lo : Nat) := unbiased o (hi +! lo) (f k *! hi +! f (k +! 1) *! lo)
structure Agg where
  (used self pl ph nl nh : Nat)
noncomputable def bindAgg (x : Agg) (k : Agg → Bool) :=
  bindN x.used fun a => bindN x.self fun b => bindN x.pl fun c => bindN x.ph fun d =>
  bindN x.nl fun e => bindN x.nh fun f => k ⟨a,b,c,d,e,f⟩
noncomputable def agg (o : Nat) (f g h : Nat → Nat) (cp : CP) (ep : EP) (i : Nat) (go : Agg → Bool) : Nat → Agg → Bool
  | 0,v => go v
  | n+1,v => bindN (atN cp.ss 1544 n) fun s =>
    bif atN s 2 12 =! i then
    bindN (selectK o (f 0) (atN s 24 0)) fun u =>
    (Nat.land u v.used =! 0) &&
    bindN (bits u 128) fun m => bindN (Nat.shiftRight s 48) fun p =>
    (U ≤! at56 p 6) && (U ≤! at56 p 7) &&
    bindN (at56 p 6 -! U) fun lo => bindN (at56 p 7 -! U) fun hi =>
    bindAgg ⟨v.used +! u, v.self +! Nat.land m (kOwn o f (atN ep.vs 880 n)),
        v.pl +! Nat.land m (kOther o g 5 hi lo), v.ph +! Nat.land m (kOther o g 9 hi lo),
        v.nl +! Nat.land m (kOther o h 7 hi lo), v.nh +! Nat.land m (kOther o h 11 hi lo)⟩ fun z =>
    agg o f g h cp ep i go n z
    else agg o f g h cp ep i go n v
noncomputable def anglesK (o : Nat) (f : Nat → Nat) (m x y z k : Nat) :=
  unbiased o (m +! diff x m +! diff y m +! diff z m) (m *! f k +! pmul f (k +! 1) x m +!
     pmul f (k +! 3) y m +! pmul f (k +! 5) z m)
noncomputable def axisK (o : Nat) (f : Nat → Nat) (m x y z : Nat) (a b c : Agg) :=
  a.self +! maxPacked o (b.pl +! c.nl) (b.ph +! c.nh) +!
    maxPacked o (anglesK o f m x y z 13) (anglesK o f m x y z 20)
noncomputable def jumpK (o : Nat) (f : Nat → Nat) (k v : Nat) :=
  let x := at56 v 0
  let l := at56 v 1
  let h := at56 v 2
  let t := unbiased o (diff x U +! diff l U +! diff h U)
    (pmul f k x U +! pmul f (k +! 2) h U +! pmul f (k +! 4) l U)
  maxPacked o t (o *! bulk) -! o *! bulk
noncomputable def sumJ (o : Nat) (f : Nat → Nat) (ep : EP) (i : Nat) :=
  sigma (fun j => jumpK o f (27 +! 6 *! j) (atN ep.js 336 (i *! 10 +! j +! 1))) 9
noncomputable def khit (k i z : Nat) := atN k 128 i ≤! 4 *! bulk +! Nat.shiftLeft (z +! 128) 44
noncomputable def axisValid (p : TP) (cp : CP) (box : Nat → Nat) (used x y z j : Nat) :=
  every (fun i => bindN (atN p.cost 360 i) fun t => bindN (atN (atN cp.it 40 i) 16 0) fun k =>
    bindN (box k) fun g =>
    (atN t 73 0 =! atN g 73 0) && (Nat.testBit g 72 ||
    (Nat.testBit used (128 *! k) &&
    bindN (Nat.shiftRight t 80) fun m =>
    (at56 m 4 =! at56 (Nat.shiftRight g 80) 0) &&
    khit x k (at56 m 0) && khit y k (at56 m 1) && khit z k (at56 m 2) &&
    (atN j 128 k ≤! Nat.shiftLeft (at56 m 3 +! 128) 44)))) cp.nl
noncomputable def emptyA : Agg := ⟨0,0,0,0,0,0⟩
-- A only. Charge 128 extra units per field in the companion paidWalk.
noncomputable def parallelK (d : Data) (n : Nat) (p : TP) (cp : CP) (ep : EP) (box : Nat → Nat) (g : SGrid) :=
  (d.k =! 11) && (Nat.shiftRight p.cost (360 *! cp.nl) =! 0) &&
  every (fun i => !(linked d (dir d n i /! 2))) 3 &&
  bindN (weight d n 0) fun i => bindN (weight d n 1) fun j => bindN (weight d n 2) fun k =>
  bindN ((i +! j +! k) /! 3) fun m =>
  bindN g.o fun o =>
  agg o g.a g.c g.b cp ep 0 (fun a =>
   agg o g.b g.a g.c cp ep 1 (fun b =>
    agg o g.c g.b g.a cp ep 2 (fun c =>
     bindN (axisK o g.a m i j k a b c) fun x =>
     bindN (axisK o g.b m j k i b c a) fun y =>
     bindN (axisK o g.c m k i j c a b) fun z =>
     bindN (sumJ o g.a ep 0 +! sumJ o g.b ep 1 +! sumJ o g.c ep 2) fun w =>
     axisValid p cp box (Nat.land a.used (Nat.land b.used c.used)) x y z w)
    cp.ns emptyA) cp.ns emptyA) cp.ns emptyA
noncomputable def paidWalk (p : TP) (cp : CP) :=
  bindN (Nat.pred (Nat.shiftLeft 1 (360 *! cp.nl)) /! Nat.pred (Nat.shiftLeft 1 360)) fun o =>
  bindN (Nat.shiftLeft (o *! (Nat.pred (Nat.shiftLeft 1 224) /! Nat.pred (Nat.shiftLeft 1 56))) 80) fun fees =>
  (Nat.land (Nat.shiftLeft fees 55) p.cost =! 0) && walk {p with cost := p.cost +! 128 *! fees}
end Cert
