module
public import T31.Point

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
structure PGrid where
  (n o keys x0 p0 m0 h0 x1 p1 m1 h1 x2 p2 m2 h2 : Nat)
noncomputable def branch (a b c i : Nat) := bif i =! 0 then a else bif i =! 1 then b else c
noncomputable def bits (m n : Nat) := Nat.shiftLeft m n -! m
noncomputable def selectX (o x v : Nat) :=
  Nat.shiftRight (Nat.land (Nat.shiftLeft o 16) (Nat.shiftLeft o 16 -! Nat.xor x (o *! v))) 16
noncomputable def ctr : Nat := 1152921504606846976
noncomputable def nodeTerm (g : PGrid) (row : Nat) :=
  forceN (atN row 2 6) fun i => forceN (Nat.shiftRight row 16) fun p =>
  forceN (selectX g.o (branch g.x0 g.x1 g.x2 i) (atN row 12 0)) fun m =>
  forceN (bits m 168) fun mask =>
  m *! (Nat.shiftLeft 1 (120 +! 12 *! i) +! (ctr +! U -! at56 p 0) *! unit) +!
    Nat.land mask (branch g.p0 g.p1 g.p2 i *! at56 p 2) -!
    Nat.land mask (branch g.m0 g.m1 g.m2 i *! at56 p 1)
noncomputable def dotAll (d : Data) (f : Nat) (p : TP) (g : PGrid) (u : Nat) :=
  bindN (Nat.land g.o (Nat.shiftRight p.values 36)) fun live =>
  bindN (bits live 168) fun mask =>
  bindN (Nat.land (Nat.shiftRight p.values 104) (bits g.o 64)) fun price =>
  bindN (g.h0 *! weight d f 0 +! g.h1 *! weight d f 1 +! g.h2 *! weight d f 2) fun ang =>
  bindN (live *! (Nat.shiftLeft 1 120 +! Nat.shiftLeft 1 132 +! Nat.shiftLeft 1 144)) fun validHits =>
  bindN (Nat.land mask u) fun a =>
  (Nat.land p.values (bits g.o 104) =! Nat.land mask g.keys) &&
  (Nat.land a (Nat.shiftLeft (bits g.o 48) 120) =! validHits) &&
  bindN (Nat.shiftLeft g.o 117) fun flags =>
  bindN (flags +! price *! unit +! ang -! (a -! validHits +! live *! ((off -! 3 *! ctr) *! unit))) fun q =>
  Nat.land flags q =! flags
noncomputable def vectorOK (d : Data) (f : Nat) (p : TP) (v : VP) (g : PGrid) :=
  v.nn ≤! 255 && (Nat.shiftRight p.values (168 *! g.n) =! 0) &&
  every (fun i => bindN (atN v.nc 352 i) fun x =>
     (atN x 16 0 ≤! 28671) && (16384 ≤! atN x 16 0) &&
     (Nat.shiftRight x 184 =! U +! Nat.shiftLeft U 56 +! Nat.shiftLeft U 112)) v.nn &&
  bindN (sigma (fun i => nodeTerm g (atN v.nc 352 i)) v.nn) fun terms => dotAll d f p g terms
end Cert
