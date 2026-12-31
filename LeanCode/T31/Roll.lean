module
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
local infixl:63 " &&! " => Nat.land
local infixl:63 " ||! " => Nat.lor
local infixl:63 " ^^! " => Nat.xor
local notation "sl" => Nat.shiftLeft
local notation "sr" => Nat.shiftRight
structure Wire where (n sw exc v t a b c j : Nat)
noncomputable def ones4 (n : Nat) := Nat.pred (sl 1 (168 *! n)) /! Nat.pred (sl 1 168)
-- Independent, possibly non-injective, lane routing. Each mask is expanded from one bit per lane.
noncomputable def send (x masks o i : Nat) :=
  forceN (bits (sr masks i &&! o) 168) fun m =>
  bif (24 ≤! i && i ≤! 38 && !(i =! 24)) then
    (x ^^! ((x ^^! sl x (sl 168 (i -! 25))) &&! m))
  else
    forceN (bif i ≤! 24 then i else i -! 39) fun k =>
    forceN (sl 168 (bif k ≤! 12 then k else 24 -! k)) fun d =>
    forceN ((x ^^! sr x d) &&! m) fun z =>
    -- The wiring patterns on the two levels must be disjoint for a swap.
    (x ^^! z ^^! sl (z &&! (m ^^! (m &&! sr m d))) d)
noncomputable def transport (masks o : Nat) : Nat → Nat → Nat
 | 0,x => x
 | i+1,x => forceN (send x masks o (63 -! i)) fun y => transport masks o i y
noncomputable def cover4 (p : TP) (w : Wire) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | n+1, i, a, b, c =>
    bindN (atN p.route 16 i) fun cmd => bindN (cmd /! 4) fun j =>
    bindN (Nat.mod cmd 4) fun axis =>
    bif axis =! 3 then
      Nat.blt j w.n && (bif Nat.testBit w.exc (168 *! j) then terminal13 p j a b c
      else atN (atN w.t 168 j) 72 0 =! a +! 16777216 *! b +! 281474976710656 *! c)
    else bindN (i +! 1) fun k =>
    bif axis =! 0 then divide a fun x y => cover4 p w n k x b c && cover4 p w n j y b c
    else bif axis =! 1 then divide b fun x y => cover4 p w n k a x c && cover4 p w n j a y c
    else divide c fun x y => cover4 p w n k a b x && cover4 p w n j a b y
noncomputable def route4 (p : TP) (w : Wire) :=
  cover4 p w 56 0 (atN p.roots 24 0) (atN p.roots 24 1) (atN p.roots 24 2)
noncomputable def ppart (w : Wire) (i : Nat) := atN w.v (168 *! w.n) i
noncomputable def wireOK (p : TP) (w : Wire) :=
  every (fun i => bindN (atN p.cost 360 i) fun t =>
    (atN t 73 0 =! atN w.t 168 i) &&
    bindN (sr t 80) fun m =>
    (at56 m 0 =! atN w.a 168 i) && (at56 m 1 =! atN w.b 168 i) &&
    (at56 m 2 =! atN w.c 168 i) && (at56 m 3 =! atN w.j 168 i)) w.n
noncomputable def paidCost (p : TP) (w : Wire) (test : TP → Bool) :=
  bindN (Nat.pred (sl 1 (360 *! w.n)) /! Nat.pred (sl 1 360)) fun o =>
  bindN (sl (o *! (Nat.pred (sl 1 224) /! Nat.pred (sl 1 56))) 80) fun fees =>
  (Nat.land (sl fees 55) p.cost =! 0) &&
  (sr p.cost (360 *! w.n) =! 0) && test {p with cost := p.cost +! 128 *! fees}
-- Comparison and small unsigned products at 168-bit spacing.
noncomputable def high4 (o x y : Nat) :=
  forceN (sl o 164) fun h => sr (h &&! (h +! x -! y)) 164
noncomputable def times36 (o x y : Nat) :=
  sigma (fun i => sl (y &&! bits (sr x i &&! o) 64) i) 36
noncomputable def safe4 (o h x y z : Nat) :=
  bindN (bits (high4 o x y) 64) fun sel =>
  bindN ((x &&! sel) +! (y -! (y &&! sel))) fun hi =>
  bindN (2 *! hi -! (x +! y)) fun delta =>
  bindN (bits (high4 o h delta) 64) fun keep =>
  bindN ((h &&! keep) -! (delta &&! keep)) fun m =>
  (high4 o z hi =! o) &&
  (high4 o (sl (times36 o h (z -! hi)) 2) (times36 o m m) =! o)
noncomputable def checkAxis (o active : Nat) (w : Wire) (eq : Nat → Nat) :=
  let v := ppart w
  let u := fun i => active &&! sr (eq i) 104 &&! bits o 64
  (bits (ones4 (7 *! w.n)) 64 &&! w.v =! w.v) &&
  (bits o 36 &&! (w.a ||! w.b ||! w.c) =! (w.a ||! w.b ||! w.c)) &&
  safe4 o w.a (u 0) (u 1) (v 0) && safe4 o w.a (u 2) (u 3) (v 1) &&
  safe4 o w.a (u 4) (u 5) (v 2) && safe4 o w.a (u 6) (u 7) (v 3) &&
  safe4 o w.b (v 0) (v 1) (v 4) && safe4 o w.b (v 2) (v 3) (v 5) &&
  safe4 o w.c (v 4) (v 5) (v 6)
noncomputable def levels (p : TP) (w : Wire) :=
  (p.goal ≤! bad -! 1) && (w.n ≤! 1024) &&
  bindN (ones4 w.n) fun o =>
  bindN (o -! (o &&! (w.exc ||! sr w.t 72))) fun live =>
  bindN (bits live 168) fun active =>
  bindN (transport w.sw (ones4 8192) 64 p.values) fun arr =>
  let eq := atN arr (168 *! w.n)
  let coord := fun i => sr w.t (12 *! i) &&! bits o 12
  (bits o 73 &&! w.t =! w.t) && (bits o 56 &&! w.j =! w.j) &&
  every (fun i =>
    bindN (sl o 36 +! coord (i % 2) +! sl (coord (2 +! i /! 2 % 2)) 12 +!
           sl (coord (4 +! i /! 4)) 24) fun key =>
    (bits live 40 &&! (eq i ^^! key)) =! 0) 8 &&
  -- Rejected/exception lanes are filled by a trivial positive upper bound.
  checkAxis o active w eq && ((high4 o (p.goal *! o) (ppart w 6 +! w.j) &&! live) =! live)
noncomputable def walk4 (p : TP) (w : Wire) :=
  levels p w && paidCost p w (fun t => wireOK t w && route4 t w)
end Cert
