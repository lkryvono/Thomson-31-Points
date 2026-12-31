module
public import T31.Check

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
structure TP where
  (goal roots route values cost refs : Nat)
noncomputable def off : Nat := 9223372036854775808
noncomputable def bad : Nat := 18446744073709551616
noncomputable def forceN (v : Nat) (k : Nat → Nat) :=
  Nat.rec (motive := fun _ => Nat) 0 (fun n _ => k n) (v +! 1)
noncomputable def curve (h x y : Nat) :=
  forceN x fun a => forceN y fun b =>
  forceN (h -! (a -! b) -! (b -! a)) fun m =>
  (a -! b) +! b +! ((m *! m +! 4 *! h -! 1) /! (4 *! h))
noncomputable def price (p : TP) (v beta allow i k : Nat) (discard : Bool) :=
  forceN (atN p.values 168 (atN v 12 i)) fun a =>
  bif atN a 40 0 =! k +! 68719476736 then
    (bif discard then atN (Nat.shiftRight a 40) 64 0 +! allow
     else bif beta =! 0 then Nat.shiftRight a 104 else
     ((Nat.shiftRight a 104 *! unit +! beta *! (atN (Nat.shiftRight a 40) 64 0 +! allow) +! 99999999999 -! beta *! off) /! unit))
  else bad
noncomputable def terminal (p : TP) (idx a b c : Nat) :=
  bindN (atN p.cost 360 idx) fun d =>
  (atN d 72 0 =! a +! 16777216 *! b +! 281474976710656 *! c) &&
  (Nat.testBit d 72 ||
    bindN (atN p.refs 160 idx) fun v => bindN (atN (Nat.shiftRight v 96) 56 0) fun beta =>
    bindN (Nat.shiftRight d 80) fun m => bindN (atN m 56 4) fun allow =>
    bindN (atN a 12 0 +! atN b 12 0 *! 4096 +! atN c 12 0 *! 16777216) fun x =>
    bindN (atN a 12 1 -! atN a 12 0) fun r =>
    bindN (4096 *! (atN b 12 1 -! atN b 12 0)) fun s =>
    bindN (16777216 *! (atN c 12 1 -! atN c 12 0)) fun t =>
    let disc := Nat.testBit v 152
    let y := price p v beta allow
    bindN (bif disc then 0 else atN m 56 0) fun u =>
    bindN (bif disc then 0 else atN m 56 1) fun w =>
    bindN (bif disc then 0 else atN m 56 2) fun z =>
    bindN (curve z (curve w (curve u (y 0 x disc) (y 1 (x +! r) disc)) (curve u (y 2 (x +! s) disc) (y 3 (x +! s +! r) disc)))
      (curve w (curve u (y 4 (x +! t) disc) (y 5 (x +! t +! r) disc)) (curve u (y 6 (x +! t +! s) disc) (y 7 (x +! t +! s +! r) disc)))) fun top =>
    bif disc then Nat.blt top off else top +! atN m 56 3 ≤! p.goal)
noncomputable def divide (x : Nat) (f : Nat → Nat → Bool) :=
  bindN (atN x 12 0) fun a => bindN (atN x 12 1) fun b =>
  bindN (a /! 128) fun l => bindN ((b -! 1) /! 128) fun h =>
  bindN (bif l =! h then (a +! b) /! 2 else ((l +! h +! 1) /! 2) *! 128) fun r =>
  Nat.blt a r && Nat.blt r b && f (r +! 4096 *! b) (a +! 4096 *! r)
noncomputable def traceTP (p : TP) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | n+1, i, a, b, c =>
    bindN (atN p.route 16 i) fun cmd => bindN (cmd /! 4) fun j =>
    bindN (Nat.mod cmd 4) fun axis =>
    bif axis =! 3 then terminal p j a b c else
    bindN (i +! 1) fun k =>
    bif axis =! 0 then divide a fun x y => traceTP p n k x b c && traceTP p n j y b c
    else bif axis =! 1 then divide b fun x y => traceTP p n k a x c && traceTP p n j a y c
    else divide c fun x y => traceTP p n k a b x && traceTP p n j a b y
noncomputable def walk (p : TP) := p.goal ≤! bad -! 1 && traceTP p 56 0 (atN p.roots 24 0) (atN p.roots 24 1) (atN p.roots 24 2)
end Cert
