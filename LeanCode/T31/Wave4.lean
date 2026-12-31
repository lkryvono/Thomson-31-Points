module
public import T31.Naturals
public import T31.Poly
public import T31.NetGeo4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Cert.Wave
local infixl:65 " +! " => Nat.add
local infixl:65 " -! " => Nat.sub
local infixl:70 " *! " => Nat.mul
local infixl:70 " /! " => Nat.div
local infixl:60 " ≤! " => Nat.ble
local infixl:60 " =! " => Nat.beq
noncomputable section

def clamp (v : Nat) := v ≤! L +! rB && L ≤! v +! rB
def two (x y h n d p q a b : Nat) :=
   p *! unit +! L *! d ≤! q *! unit +! x *! d &&
   (b +! L *! d *! unit) *! 3072 +! Z.cap n *! d *! h *! h ≤! (a +! y *! d *! unit) *! 3072
def leg (x y h r i : Nat) :=
   bindN (fieldP x i) fun p => bindN (fieldP y i) fun q =>
     clamp p && clamp q && Z.compute unit r (i +! 1) (two p q h (i +! 1))
def fixedR (m a : Nat) :=
   bindN (at40 m 0) fun r =>
   51900000000 ≤! r && r ≤! 106230000000 &&
   2 *! r *! at40 m 1 ≤! unit *! unit && invTable m r a
def inner (m s h : Nat) :=
   bindN (Nat.shiftRight m 752 +! laneBias) fun t =>
   bindN (Nat.shiftRight s 752 +! laneBias) fun z =>
     biasOK t && biasOK z && every (leg t z h (at40 m 0)) 24
def col (d : Data) (k j : Nat) (mesh span : Nat → Nat) :=
   bindN (at40 d.kn k) fun a => bindN (geometry d (k +! 1)) fun b =>
   bindN ((b -! a +! 127) /! 128) fun h =>
   bindN (mesh (k *! 128 +! j)) fun m => bindN (span k) fun s =>
    (at40 m 0 =! a +! ((b -! a) *! j) /! 128) &&
    inner m s h
def endR (d : Data) (k : Nat) (span : Nat → Nat) (v : Nat) :=
   bindN (at40 d.kn k) fun a => bindN (span k) fun s =>
   (at40 s 0 =! a) && (unit *! unit *! unit *! unit ≤! at40 s 1 *! a *! a *! a) &&
   invTable s (geometry d (k +! 1)) v
end
end Cert.Wave
