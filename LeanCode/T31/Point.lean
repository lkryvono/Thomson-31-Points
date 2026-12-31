module
public import T31.Tree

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
structure VP where
  (nn np nw nc ix : Nat)
noncomputable def U : Nat := 36028797018963968
noncomputable def at56 (u i : Nat) := atN u 56 i
noncomputable def mkVec (v : VP) (i : Nat) :=
  bindN (atN v.nc 352 i) fun p => bindN (Nat.shiftRight p 16) fun q =>
  bindN (at56 q 3) fun u => bindN (at56 q 4) fun b => bindN (at56 q 5) fun z =>
  bindN (Nat.shiftLeft 1 1040 +! U +! Nat.shiftLeft (at56 q 1) 104 +! Nat.shiftLeft (at56 q 2) 208 +!
     Nat.shiftLeft (U -! u) 312 +! Nat.shiftLeft (U -! b) 520 +! Nat.shiftLeft (U -! z) 728 -!
      (at56 q 0 +! Nat.shiftLeft (u -! U) 416 +! Nat.shiftLeft (b -! U) 624 +! Nat.shiftLeft (z -! U) 832)) fun a =>
    atN v.nw 1064 i =! atN p 16 0 +! Nat.shiftLeft a 16
noncomputable def dir (d : Data) (f i : Nat) := atN d.F 8 (3 *! f +! i)
noncomputable def weight (d : Data) (f i : Nat) := at40 d.h (orient d (dir d f i) 2)
noncomputable def axVec (d : Data) (f : Nat) := Nat.shiftLeft (weight d f 0) 936 +!
  Nat.shiftLeft (weight d f 1) 2080 +! Nat.shiftLeft (weight d f 2) 3224
noncomputable def readN (v : VP) (x i : Nat) (k : Nat → Bool) :=
  bindN (atN v.nw 1064 (atN (Nat.shiftRight x 16) 8 i)) fun a => k a
noncomputable def dotPrice (g h a b c : Nat) :=
  atN (Nat.shiftRight g 104 *! (h +! Nat.shiftRight a 16 +! Nat.shiftLeft (Nat.shiftRight b 16) 1144 +!
      Nat.shiftLeft (Nat.shiftRight c 16) 2288) +! Nat.shiftLeft 1 3327 +! Nat.shiftLeft 1 3431) 104 32
noncomputable def points (d : Data) (f : Nat) (p : TP) (v : VP) (grid : Nat → Nat) :=
  (Nat.shiftRight p.values (168 *! v.np) =! 0) && (Nat.shiftRight v.nw (1064 *! v.nn) =! 0) &&
  every (mkVec v) v.nn && bindN (axVec d f) fun h =>
  every (fun i => bindN (atN p.values 168 i) fun t => bindN (atN v.ix 40 i) fun w =>
    bindN (grid (atN w 16 0)) fun g =>
    (atN g 104 0 =! atN t 104 0) &&
    readN v w 0 fun a => readN v w 1 fun b => readN v w 2 fun c =>
      (atN a 16 0 =! 16384 +! atN t 12 0) && (atN b 16 0 =! 20480 +! atN t 12 1) &&
      (atN c 16 0 =! 24576 +! atN t 12 2) &&
      (dotPrice g h a b c +! off *! unit ≤! Nat.shiftLeft 1 103 +! unit *! Nat.shiftRight t 104)) v.np
end Cert
