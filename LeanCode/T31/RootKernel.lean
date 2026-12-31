module
public import T31.Anchor31
public import T31.RootData
public import T31.CAP.Interval.Kernel

@[expose] public section

/-! P1. Evaluate exactly the normalized chart, gradient, and Hessian. The
midpoints here have precision 177, so all input dyadics are exact. Each operation
propagates a radius and a success flag using CAP.Interval. Matrix products keep
the full precision through the summation. No native reduction is needed. -/
namespace T31.Root
open CAP CAP.Interval Anchor31
noncomputable section

abbrev Ball := Nat × Nat × Bool
abbrev Vec := Ball × Ball × Ball
def p : Nat := 177
def scale : Nat := Nat.shiftLeft 1 p
def bias : Nat := Nat.shiftLeft 1 217
def unitB : Nat := Nat.shiftLeft scale 18

def allN (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i a => a && f i) n
def sumN (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i a => Nat.add a (f i)) n

def zero : Ball := (bias,0,true)
def one : Ball := (Nat.add bias scale,0,true)
def add := fadd bias
def sub := fsub bias
def mul := fmul p bias
def intBall (z : Int) : Ball :=
  (Nat.sub (Nat.add bias z.toNat) (-z).toNat, 0,
    Nat.ble (-z).toNat (Nat.add bias z.toNat))
def sumBalls (n : Nat) (f : Nat → Ball) : Ball :=
  Nat.rec (motive := fun _ => Ball) zero (fun i a => add a (f i)) n
def vadd (x y : Vec) : Vec := (add x.1 y.1, add x.2.1 y.2.1, add x.2.2 y.2.2)
def vsub (x y : Vec) : Vec := (sub x.1 y.1, sub x.2.1 y.2.1, sub x.2.2 y.2.2)
def smul (r : Ball) (x : Vec) : Vec := (mul r x.1, mul r x.2.1, mul r x.2.2)
def dot (x y : Vec) : Ball :=
  add (add (mul x.1 y.1) (mul x.2.1 y.2.1)) (mul x.2.2 y.2.2)
def triple (u v w : Vec) : Ball :=
  dot u (sub (mul v.2.1 w.2.2) (mul v.2.2 w.2.1),
         sub (mul v.2.2 w.1) (mul v.1 w.2.2),
         sub (mul v.1 w.2.1) (mul v.2.1 w.1))

/-- A fixed number of Newton iterations proposes an integer square root.
fsqrt verifies both enclosing inequalities independently of how t was chosen. -/
def rootGuess (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (Nat.shiftLeft scale 1)
    (fun _ x => Nat.shiftRight (Nat.add x (Nat.div n x)) 1) 11
def rsqrt (x : Ball) : Ball :=
  finv p bias (fsqrt p bias x (rootGuess (Nat.shiftLeft (Nat.sub x.1 bias) p)))

def base (i : Nat) : Vec :=
  let v := chartData.getD i (0,0,0)
  (intBall v.1,intBall v.2.1,intBall v.2.2)
def T (a : Nat) := base (Nat.add 31 a)
def vertex (a : Nat) := Nat.div (Nat.add a 3) 2
def rad (n : Nat) := Nat.add 1 (Nat.div scale (Nat.pow 10 n))
def large := rad 12
def tiny := rad 29

def U (r i : Nat) : Vec :=
  let step := fun a => smul (bias,r,true) (T a)
  vadd (base i) (if i = 0 then (zero,zero,zero) else
    if i = 1 then step 0 else
      vadd (step (Nat.sub (Nat.mul 2 i) 3)) (step (Nat.sub (Nat.mul 2 i) 2)))
def invLen (r i : Nat) := rsqrt (dot (U r i) (U r i))
def pos (r i : Nat) := smul (invLen r i) (U r i)
def vel (r a : Nat) := smul (invLen r (vertex a)) (T a)
def height (r a : Nat) := dot (pos r (vertex a)) (vel r a)
def D (r a : Nat) := vsub (vel r a) (smul (height r a) (pos r (vertex a)))
def t (r i j : Nat) := dot (pos r i) (pos r j)
def q (r i j : Nat) :=
  let u := sub one (t r i j)
  rsqrt (add u u)
def w (r i j : Nat) :=
  let x := q r i j
  mul (mul x x) x
def z (r i j : Nat) :=
  let h := mul (mul (w r i j) (q r i j)) (q r i j)
  add (add h h) h
def partialT (r a j : Nat) := dot (D r a) (pos r j)

def gradient (a : Nat) :=
  let i := vertex a
  sumBalls 31 fun j => if i = j then zero else mul (w 0 i j) (partialT 0 a j)

def hessian (a b : Nat) :=
  let i := vertex a
  let j := vertex b
  let u := dot (D large a) (D large b)
  if i = j then
    sumBalls 31 fun k => if i = k then zero else
      let x := partialT large a k
      let y := partialT large b k
      let h := add (add (mul x (height large b)) (mul y (height large a))) (mul u (t large i k))
      sub (mul (mul x y) (z large i k)) (mul h (w large i k))
  else
    add (mul (mul (partialT large a j) (partialT large b i)) (z large i j)) (mul u (w large i j))

def magnitude (a b : Nat) := Nat.add (Nat.sub a b) (Nat.sub b a)
def coeff (i k : Nat) := slot 20 (inverseRows.getD i 0) k
def cpos (i k : Nat) := Nat.sub (coeff i k) 524288
def cneg (i k : Nat) := Nat.sub 524288 (coeff i k)

/-- Upper bound on |B_i · v - δ| in units of 2^(-195).
The flags of the input vector are checked separately, once per entry. -/
def residual (i δ : Nat) (v : Nat → Ball) : Nat :=
  let P := sumN 59 fun k => Nat.mul (cpos i k) (v k).1
  let N := sumN 59 fun k => Nat.mul (cneg i k) (v k).1
  let L := Nat.mul bias (sumN 59 (cneg i))
  let R := Nat.mul bias (sumN 59 (cpos i))
  let e := sumN 59 fun k => Nat.mul (Nat.add (cpos i k) (cneg i k)) (v k).2.1
  Nat.add e (magnitude (Nat.add P L) (Nat.add δ (Nat.add N R)))
def stepOK := (allN 59 fun a => (gradient a).2.2) &&
  allN 59 fun i => Nat.ble (Nat.mul (Nat.pow 10 40) (residual i 0 gradient)) unitB
def slope (i : Nat) := sumN 59 fun j =>
  residual i (if i = j then unitB else 0) (fun a => hessian a j)
def hessianOK := allN 59 fun a => allN 59 fun b => (hessian a b).2.2
def rowOK (i : Nat) := Nat.blt (Nat.mul 2 (slope i)) unitB

def positive (b : Ball) := b.2.2 && Nat.blt (Nat.add bias b.2.1) b.1
def nonzero (b : Ball) := b.2.2 && Nat.blt b.2.1 (magnitude b.1 bias)
def isZero (b : Ball) := b.2.2 && Nat.beq b.1 bias && Nat.beq b.2.1 0
def chartOK :=
  Nat.beq chartData.length 90 &&
  isZero (base 0).1 && isZero (base 0).2.1 && positive (base 0).2.2 &&
  isZero (base 1).2.1 && isZero (T 0).2.1 &&
  positive (pos large 1).1 && nonzero (triple (base 1) (T 0) (zero,one,zero)) &&
  (allN 29 fun k => nonzero (triple (base (Nat.add k 2))
    (T (Nat.add (Nat.mul 2 k) 1)) (T (Nat.add (Nat.mul 2 k) 2)))) &&
  (allN 31 fun i => positive (invLen large i) &&
    allN i fun j => positive (q large i j))

def energyBall := sumBalls 31 fun i => sumBalls i fun j => q tiny i j
def energyOK :=
  let v := energyBall
  let lo := Nat.sub (Nat.sub v.1 bias) v.2.1
  let hi := Nat.sub (Nat.add v.1 v.2.1) bias
  v.2.2 &&
  Nat.ble (Nat.mul 3855308380632994252049248 scale) (Nat.mul lo (Nat.pow 10 22)) &&
  Nat.ble (Nat.mul hi (Nat.pow 10 22)) (Nat.mul 3855308380632994252049249 scale)

def anchor (i : Nat) := slot 5 anchorWord i
def gram (i j : Nat) := slot 38 (gramRows.getD i 0) j
def anchored (i j : Nat) := t tiny (anchor i) (anchor j)
def distSq (i j : Nat) :=
  let a := sub one (anchored i j)
  add a a
def short (b : Ball) :=
  Nat.blt (Nat.mul (Nat.add b.1 b.2.1) 1000000)
    (Nat.add (Nat.mul bias 1000000) (Nat.mul 727609 scale))
def long (b : Ball) :=
  Nat.blt (Nat.add (Nat.mul (Nat.add bias b.2.1) 100) (Nat.mul scale 81))
    (Nat.mul b.1 100)
def gramOK (i j : Nat) :=
  let u := anchored i j
  let r := distSq i j
  let M := Nat.pow 10 11
  let a := Nat.add (Nat.mul M u.1) (Nat.mul 137438953472 scale)
  let b := Nat.add (Nat.mul M bias) (Nat.mul (gram i j) scale)
  r.2.2 && Nat.blt (Nat.add (magnitude a b) (Nat.mul M u.2.1)) scale &&
    (short r || long r)
def pairsOK :=
  (allN 31 fun i => Nat.blt (anchor i) 31 &&
    allN i fun j => (!Nat.beq (anchor i) (anchor j)) && gramOK i j) &&
  Nat.beq (sumN 31 fun i => sumN i fun j => (short (distSq i j)).toNat) 87

end
end T31.Root
