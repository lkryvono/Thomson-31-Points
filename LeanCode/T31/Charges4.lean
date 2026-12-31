module
public import T31.Blocks
public import T31.CoupledVec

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
-- Upper support of the interval [l,h] at the signed geometric factor in columns k,k+1.
noncomputable def iv4 (o : Nat) (f : Nat → Nat) (k l h : Nat) :=
  o *! bulk +! h *! f k +! l *! f (k +! 1) +! (2 *! U *! ctr) *! o -!
    (U *! (f k +! f (k +! 1)) +! ((l +! h) *! ctr) *! o)
noncomputable def own4 (o : Nat) (f : Nat → Nat) (p : Nat) :=
  let a := lane p 0
  let b := lane p 1
  let c := lane p 2
  let d := lane p 3
  let e := lane p 4
  let k := lane p 5
  unbiased o (diff a U +! diff b U +! diff c U +! diff d U +! diff e U +! diff k U)
    (pmul f 3 a U +! pmul f 1 b U +! pmul f 27 c U +! pmul f 29 d U +! pmul f 31 e U +! pmul f 1 k U)
structure Slots where
  (used self pl ph nl nh zl zh jl jh kl kh : Nat)
noncomputable def bindSlots (x : Slots) (k : Slots → Bool) :=
  bindN x.used fun a => bindN x.self fun b => bindN x.pl fun c => bindN x.ph fun d =>
  bindN x.nl fun e => bindN x.nh fun f => bindN x.zl fun g => bindN x.zh fun h =>
  bindN x.jl fun i => bindN x.jh fun j => bindN x.kl fun l => bindN x.kh fun m =>
  k ⟨a,b,c,d,e,f,g,h,i,j,l,m⟩
noncomputable def off4 (o : Nat) (f : Nat → Nat) (k l h a : Nat) :=
  iv4 o f k l h +! unbiased o (diff a U) (pmul f 1 (2 *! U -! a) U)
noncomputable def agg4 (o : Nat) (f g h : Nat → Nat) (cp : CP) (ep : EP) (i : Nat)
    (go : Slots → Bool) : Nat → Slots → Bool
  | 0,v => go v
  | n+1,v => bindN (atN cp.ss 1544 n) fun s =>
    bif atN s 2 12 =! i then
    bindN (selectK o (f 0) (atN s 24 0)) fun u =>
    (Nat.land u v.used =! 0) &&
    bindN (bits u 128) fun m => bindN (Nat.shiftRight s 48) fun p =>
    bindN (at56 p 0) fun l => bindN (at56 p 1) fun r =>
    bindN (at56 p 6) fun lo => bindN (at56 p 7) fun hi =>
    let ap := fun x y => x +! Nat.land m y
    bindSlots ⟨v.used +! u, ap v.self (own4 o f (atN ep.vs 880 n) +!
        maxPacked o (iv4 o f 33 (at56 p 2) (at56 p 3)) (iv4 o f 35 (at56 p 2) (at56 p 3))),
        ap v.pl (iv4 o g 5 lo hi), ap v.ph (iv4 o g 9 lo hi),
        ap v.nl (iv4 o h 7 lo hi), ap v.nh (iv4 o h 11 lo hi),
        ap v.zl (iv4 o f 37 l r), ap v.zh (iv4 o f 39 l r),
        ap v.jl (off4 o g 37 l r (at56 p 5)), ap v.jh (off4 o g 39 l r (at56 p 5)),
        ap v.kl (off4 o h 37 l r (at56 p 4)), ap v.kh (off4 o h 39 l r (at56 p 4))⟩ fun z =>
    agg4 o f g h cp ep i go n z
    else agg4 o f g h cp ep i go n v
noncomputable def axis4 (o : Nat) (f : Nat → Nat) (m x y z : Nat) (a b c : Slots) :=
  a.self +! maxPacked o (b.pl +! c.nl) (b.ph +! c.nh) +!
    maxPacked o (anglesK o f m x y z 13) (anglesK o f m x y z 20) +!
    maxPacked o (a.zl +! b.jl +! c.kl) (a.zh +! b.jh +! c.kh)
noncomputable def jump4 (o : Nat) (f : Nat → Nat) (k v : Nat) :=
  let x := at56 v 0
  let l := at56 v 1
  let h := at56 v 2
  let a := at56 v 3
  let b := at56 v 4
  let c := at56 v 5
  let t := unbiased o (diff x U +! diff l U +! diff h U +! diff a U +! diff b U +! diff c U)
    (pmul f k x U +! pmul f (k +! 2) h U +! pmul f (k +! 4) l U +!
     pmul f (k +! 6) a U +! pmul f (k +! 8) b U +! pmul f (k +! 10) c U)
  maxPacked o t (o *! bulk) -! o *! bulk
noncomputable def sum4 (o : Nat) (f : Nat → Nat) (ep : EP) (i len : Nat) :=
  sigma (fun j => jump4 o f (41 +! 12 *! j) (atN ep.js 336 (i *! len +! j +! 1))) (len -! 1)
noncomputable def hit4 (k i z : Nat) := atN k 128 i ≤! 10 *! bulk +! Nat.shiftLeft (z +! 128) 46
noncomputable def valid4 (p : TP) (cp : CP) (hdr used x y z j : Nat) :=
  every (fun i => bindN (atN p.cost 360 i) fun t =>
    bindN (atN hdr 144 i) fun g =>
    (atN t 73 0 =! atN g 73 0) && (Nat.testBit g 72 ||
    (Nat.testBit used (128 *! i) &&
    bindN (Nat.shiftRight t 80) fun m =>
    (at56 m 4 =! at56 (Nat.shiftRight g 80) 0) &&
    hit4 x i (at56 m 0) && hit4 y i (at56 m 1) && hit4 z i (at56 m 2) &&
    (atN j 128 i ≤! Nat.shiftLeft (at56 m 3 +! 128) 46)))) cp.nl
noncomputable def nil4 : Slots := ⟨0,0,0,0,0,0,0,0,0,0,0,0⟩
noncomputable def parallel4 (d : Data) (n : Nat) (p : TP) (cp : CP) (ep : EP) (hdr : Nat) (g : SGrid) :=
  (Nat.shiftRight p.cost (360 *! cp.nl) =! 0) &&
  bindN (weight d n 0) fun i => bindN (weight d n 1) fun j => bindN (weight d n 2) fun k =>
  bindN ((i +! j +! k) /! 3) fun m =>
  bindN g.o fun o =>
  agg4 o g.a g.c g.b cp ep 0 (fun a =>
   agg4 o g.b g.a g.c cp ep 1 (fun b =>
    agg4 o g.c g.b g.a cp ep 2 (fun c =>
     bindN (axis4 o g.a m i j k a b c) fun x =>
     bindN (axis4 o g.b m j k i b c a) fun y =>
     bindN (axis4 o g.c m k i j c a b) fun z =>
     bindN (d.k -! 1) fun len =>
     bindN (sum4 o g.a ep 0 len +! sum4 o g.b ep 1 len +! sum4 o g.c ep 2 len) fun w =>
     valid4 p cp hdr (Nat.land a.used (Nat.land b.used c.used)) x y z w)
    cp.ns nil4) cp.ns nil4) cp.ns nil4
noncomputable def paid13 (p : TP) (cp : CP) :=
  bindN (Nat.pred (Nat.shiftLeft 1 (360 *! cp.nl)) /! Nat.pred (Nat.shiftLeft 1 360)) fun o =>
  bindN (Nat.shiftLeft (o *! (Nat.pred (Nat.shiftLeft 1 224) /! Nat.pred (Nat.shiftLeft 1 56))) 80) fun fees =>
  (Nat.land (Nat.shiftLeft fees 55) p.cost =! 0) && walk13 {p with cost := p.cost +! 128 *! fees}
end Cert
