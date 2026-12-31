module
public import T31.AuxRad

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
namespace Cert.Z
noncomputable section
local infixl:65 " +! " => Nat.add
local infixl:65 " -! " => Nat.sub
local infixl:70 " *! " => Nat.mul
local infixl:70 " /! " => Nat.div
local infixl:60 " ≤! " => Nat.ble
def mu (n k : Nat) := (n -! k) *! (n +! k +! 1)
def topN (n : Nat) : Nat → Nat
 | 0 => 1
 | k+1 => topN n k *! mu n k
def topD : Nat → Nat
 | 0 => 1
 | k+1 => topD k *! (2 *! (k +! 1))
abbrev Test := Nat → Nat → Nat → Nat → Nat → Bool
def down (u o n : Nat) (test : Test) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
 | 0,d,p,q,a,b =>
   test d p q a b
 | k+1,d,p,q,a,b =>
   bindN (2 *! u *! u) fun e =>
   bindN (e *! e *! mu n k) fun t =>
   bindN (2 *! (k +! 1) *! e *! e) fun v =>
   bindN (2 *! (k +! 1) *! e *! o) fun w =>
   bindN ((2 *! e -! o) *! o) fun f =>
   bindN (p *! v +! q *! w +! b *! f) fun i =>
   bindN (q *! v +! p *! w +! a *! f) fun j =>
   bindN (d *! t) fun y =>
   bif Nat.beq k 0 then test y i j ((o *! a +! u *! u *! q) *! t) ((o *! b +! u *! u *! p) *! t)
   else down u o n test k y i j (p *! t) (q *! t)
def compute (u r n : Nat) (test : Test) :=
  down u (r *! r) n test n (topD n) (topN n n) 0 0 0
def cap (n : Nat) :=
  (16 *! topN n 4 +! 192 *! topN n 3 +! 144 *! topN n 2)
-- denominator 384
def amount (i j : Nat) := at40 (IvCosts i) j
def charge (i j : Nat) := min (amount i j) (min (amount (i -! 1) j) (amount (min (i +! 1) 1148) j))
def dr (i j : Nat) (d p q a b : Nat) :=
  (atN (rad j) 96 i +! 2 *! amount i j) *! d +! 2 *! unit *! p ≤!
      4 *! unit *! d +! 2 *! unit *! q &&
  (b *! 3072 +! cap (j +! 1) *! d) *! unit ≤!
     a *! 3072 *! unit +! 3072 *! 1000000 *! 8000000 *! charge i j *! d
def sample (i : Nat) :=
  bindN (852 +! i) fun r =>
  (atN Radq24 96 i +! 50000) *! r ≤! 1000 *! unit &&
  (atN Radq25 96 i +! 25000) *! 1000000 ≤! r *! r *! unit &&
  every (fun j => compute 1000 r (j +! 1) (dr i j)) 24
end
end Cert.Z
