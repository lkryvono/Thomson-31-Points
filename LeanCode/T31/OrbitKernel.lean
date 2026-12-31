module
public import T31.OrbitData
public import T31.RootKernel

@[expose] public section

/-! Ten-dimensional fixed point check in normalized orbit coordinates.
The i-th equation is one component of the projected force, evaluated at
a representative in the orbit of the i-th variable. -/
namespace T31.Orbit
open T31.Root
noncomputable section

def allF {n : ℕ} [NeZero n] (f : Fin n → Bool) := allN n fun i => f (Fin.ofNat n i)
def sumF {n : ℕ} [NeZero n] (f : Fin n → Ball) := sumBalls n fun i => f (Fin.ofNat n i)
def mag (x : Ball) := Nat.add (magnitude x.1 bias) x.2.1
def ce (a : A) := intBall (centerInt a)
def bij (i j : A) := intBall (inverseInt i j)
def wide := rad 5
def box (r : Nat) (a : A) : Ball := ((ce a).1,r,(ce a).2.2)
def select (r n : Nat) := if h : n < 10 then box r ⟨n,h⟩ else if n = 10 then one else sub zero one
def u (r : Nat) (i : I) (k : K) := select r (code i k)
def du (b : A) (i : I) (k : K) := if code i k = b.val then one else zero
def ip (x y : K → Ball) := sumF fun k : K => mul (x k) (y k)
def dif (x y : K → Ball) := fun k => sub (x k) (y k)
def len (r : Nat) (i : I) := rsqrt (ip (u r i) (u r i))
def x (r : Nat) (i : I) (k : K) := mul (len r i) (u r i k)
def dx (b : A) (i : I) (k : K) :=
  mul (len wide i) (sub (du b i k) (mul (ip (x wide i) (du b i)) (x wide i k)))
def qv (r : Nat) (i j : I) :=
  let v := dif (x r i) (x r j)
  rsqrt (ip v v)
def dqv (b : A) (i j : I) :=
  let v := dif (x wide i) (x wide j)
  let dv := dif (dx b i) (dx b j)
  let q := qv wide i j
  mul (sub zero (mul (mul q q) q)) (ip v dv)
def force (r : Nat) (i j : I) (k : K) :=
  let q := qv r i j
  let t := ip (x r i) (x r j)
  mul (mul (mul q q) q) (sub (x r j k) (mul t (x r i k)))
def dforce (b : A) (i j : I) (k : K) :=
  let q := qv wide i j
  let dq := dqv b i j
  let t := ip (x wide i) (x wide j)
  let dt := add (ip (dx b i) (x wide j)) (ip (x wide i) (dx b j))
  let v := sub (x wide j k) (mul t (x wide i k))
  let dv := sub (dx b j k) (add (mul dt (x wide i k)) (mul t (dx b i k)))
  let z := mul (mul q q) dq
  add (mul (add (add z z) z) v) (mul (mul (mul q q) q) dv)
def force0 (a : A) :=
  let i := (sample a).1
  sumF fun j : I => if i = j then zero else force 0 i j (sample a).2
def jac (a b : A) :=
  let i := (sample a).1
  sumF fun j : I => if i = j then zero else dforce b i j (sample a).2
def start (a : A) := sumF fun k : A => mul (bij a k) (force0 k)
def defect (a b : A) :=
  sub (if a=b then one else zero) (sumF fun k : A => mul (bij a k) (jac k b))
def lip (a : A) := sumN 10 fun k => mag (defect a (Fin.ofNat 10 k))

def slopeTest := allF fun a : A => (allF fun b : A => (defect a b).2.2) &&
  Nat.ble (Nat.mul 2 (lip a)) scale
def stepTest := allF fun a : A => (start a).2.2 &&
  Nat.ble (Nat.mul (Nat.pow 10 40) (mag (start a))) scale
def regularTest := allF fun i : I => (len wide i).2.2 &&
  allF fun j : I => (i == j) || (qv wide i j).2.2
def energyB := sumF fun i : I => sumF fun j : I => if i < j then qv tiny i j else zero
def energyTest :=
  let lo := Nat.sub (Nat.sub energyB.1 bias) energyB.2.1
  let hi := Nat.sub (Nat.add energyB.1 energyB.2.1) bias
  energyB.2.2 &&
  Nat.ble (Nat.mul 3855308380632994252049248 scale) (Nat.mul lo (Nat.pow 10 22)) &&
  Nat.ble (Nat.mul hi (Nat.pow 10 22)) (Nat.mul 3855308380632994252049249 scale)
def gramTest := allF fun i : I => allF fun j : I =>
  let v := ip (x tiny i) (x tiny j)
  let m := Nat.pow 10 11
  let a := Nat.add (Nat.mul m v.1) (Nat.mul 137438953472 scale)
  let b := Nat.add (Nat.mul m bias) (Nat.mul (gram i.val j.val) scale)
  (i == j) || (v.2.2 && Nat.blt (Nat.add (magnitude a b) (Nat.mul m v.2.1)) scale)
end
end T31.Orbit
