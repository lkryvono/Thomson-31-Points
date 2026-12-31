module
public import T31.Blocks
public import T31.Charges4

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
noncomputable def ivG (o : Nat) (f : Nat → Nat) (k l h : Nat) :=
  o *! bulk +! h *! f k +! l *! f (k +! 1) +! (2 *! U *! ctr +! (U -! h) +! (U -! l)) *! o -!
    (U *! (f k +! f (k +! 1)) +! ((l +! h) *! ctr) *! o)
noncomputable def offG (o : Nat) (f : Nat → Nat) (k l h a : Nat) :=
  ivG o f k l h +! unbiased o (diff a U) (pmul f 1 (2 *! U -! a) U)
noncomputable def aggG (o : Nat) (f g h : Nat → Nat) (cp : CP) (ep : EP) (i : Nat)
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
        maxPacked o (ivG o f 33 (at56 p 2) (at56 p 3)) (ivG o f 35 (at56 p 2) (at56 p 3))),
        ap v.pl (ivG o g 5 lo hi), ap v.ph (ivG o g 9 lo hi),
        ap v.nl (ivG o h 7 lo hi), ap v.nh (ivG o h 11 lo hi),
        ap v.zl (ivG o f 37 l r), ap v.zh (ivG o f 39 l r),
        ap v.jl (offG o g 37 l r (at56 p 5)), ap v.jh (offG o g 39 l r (at56 p 5)),
        ap v.kl (offG o h 37 l r (at56 p 4)), ap v.kh (offG o h 39 l r (at56 p 4))⟩ fun z =>
    aggG o f g h cp ep i go n z
    else aggG o f g h cp ep i go n v
noncomputable def parallelG (d : Data) (n : Nat) (p : TP) (cp : CP) (ep : EP) (hdr : Nat) (g : SGrid) :=
  (Nat.shiftRight p.cost (360 *! cp.nl) =! 0) &&
  bindN (weight d n 0) fun i => bindN (weight d n 1) fun j => bindN (weight d n 2) fun k =>
  bindN ((i +! j +! k) /! 3) fun m =>
  bindN g.o fun o =>
  aggG o g.a g.c g.b cp ep 0 (fun a =>
   aggG o g.b g.a g.c cp ep 1 (fun b =>
    aggG o g.c g.b g.a cp ep 2 (fun c =>
     bindN (axis4 o g.a m i j k a b c) fun x =>
     bindN (axis4 o g.b m j k i b c a) fun y =>
     bindN (axis4 o g.c m k i j c a b) fun z =>
     bindN (d.k -! 1) fun len =>
     bindN (sum4 o g.a ep 0 len +! sum4 o g.b ep 1 len +! sum4 o g.c ep 2 len) fun w =>
     valid4 p cp hdr (Nat.land a.used (Nat.land b.used c.used)) x y z w)
    cp.ns nil4) cp.ns nil4) cp.ns nil4
end Cert
