module
public import T31.Pure13
@[expose] public section
noncomputable section
namespace G16
namespace Speed.G
def spread (x : Nat) :=
  let u := Nat.land x (mask 4512)
  let v := Nat.mul u (strideOnes 4512 47)
  let d := Nat.land v (Nat.mul (strideOnes 4608 47) (mask 96))
  Nat.lor d (Nat.shiftLeft (get x 47) 216576)
def byRow (x : Nat) := Nat.mul (spread x) (ones 48)
def byCol (x : Nat) := replicateRows x 48 48
-- An active slope supplies two successive lower potentials.
def step (x A y : Nat) :=
  narrow 48 y && allGE 2304 (Nat.add (byRow x) A) (Nat.add (byCol y) (Nat.mul H (ones 2304)))
def column (A b : Nat) :=
  Nat.land (Nat.shiftRight A (Nat.mul b 96)) (Nat.mul (strideOnes 4608 48) (mask 96))
def marks := Nat.shiftLeft (strideOnes 4608 48) 95
def finish (V x : Nat) :=
  Nat.land marks (Nat.sub (Nat.add marks x) (Nat.mul (strideOnes 4608 48) (Nat.add H V)))

end Speed.G
namespace Orbit
open Speed
def compare (J K U P l r den k : Nat) :=
  let left := Nat.add (Nat.add (Nat.mul l J) (Nat.mul r K)) (Nat.mul den P)
  let right := Nat.add (Nat.mul den U) (Nat.mul (G.ones 2304)
    (Nat.add (Nat.mul (Nat.add l r) G.H) (Nat.mul den k)))
  G.allGE 2304 left right

def guard (l r den k : Nat) :=
  Nat.blt l (2^36) && Nat.blt r (2^36) && Nat.blt den (2^36) && Nat.blt k (2^47)
def left (a v y : Nat) := 100000000+a*v-y
def right (a u y : Nat) := y-(100000000+a*u)
def den (u v : Nat) := 3000000*(v-u)
def point (a z : Nat) := 100*a+z
def mix (J K U P a u v y cost : Nat) :=
  let l := left a v y
  let r := right a u y
  let d := den u v
  (Nat.blt u v && Nat.ble (100000000+a*u) y && Nat.ble y (100000000+a*v)) &&
  (G.narrow 2304 J && G.narrow 2304 K && G.narrow 2304 U && G.narrow 2304 P) &&
  guard l r d cost && Orbit.compare J K U P l r d cost

/-- Two input matrices and a common requested slope. At an exact slope
the second input is a duplicate, used only with zero weight. -/
structure Offer where
  J : Nat
  K : Nat
  P : Nat
  a : Nat
  u : Nat
  v : Nat
  y : Nat
  tax : Nat
  U : Nat
  z : Nat
def Offer.check (d : Offer) :=
  mix d.J d.K d.U (G.byRow d.P) d.a d.u d.v d.y d.tax &&
    Nat.ble (21*(mx (point d.a d.z) d.y-mn (point d.a d.z) d.y)) (2*d.tax)
abbrev Ticket := {o : Offer // o.check = true}
namespace Path
def phi (A : Nat → Nat) (b tape : Nat) : Nat → Nat
 | 0 => field (A 0) 4608 b
 | n+1 => field tape 4608 n

def check (A : Nat → Nat) (b tape : Nat) : Nat → Bool
 | 0 => true
 | n+1 => G.step (phi A b tape n) (A (n+1)) (phi A b tape (n+1)) && check A b tape n

def attempt (A : Nat → Nat) (n b tape V : Nat) :=
  if check A b tape n then
    G.finish V (Nat.add (G.spread (phi A b tape n)) (G.column (A (n+1)) b))
  else 0

abbrev Choices := List (Nat × Nat)
def options (M : Nat → Nat → Nat) (n b V : Nat) : Choices → Nat
 | [] => 0
 | p::ps => Nat.lor (attempt (M p.1) n b p.2 V) (options M n b V ps)
def cyclic (M : Nat → Nat → Nat) (n V : Nat) (opts : Nat → Choices) :=
  Nat.blt V (2^47) && (List.range 48).all fun b =>
    Nat.beq (options M n b V (opts b)) G.marks

end Path

structure Wheel where
  n : Nat
  offer : Nat → Nat → Ticket
  V : Nat
  Z : Nat → Nat
  bare : Int
  score : Int
namespace Wheel
variable (d : Wheel)
def M (j i : Nat) := (d.offer j i).val.U
def aligned (p : Nat × Nat) :=
  (List.range (d.n+2)).all fun i => Nat.beq (d.offer p.1 i).val.z (d.Z p.1)
def check (opts : Nat → Path.Choices) :=
  Path.cyclic d.M d.n d.V opts &&
  (List.range 48).all (fun b => (opts b).all d.aligned) &&
  decide (d.score ≤ d.bare + (d.V:Int) - G.H)
def Valid := ∃ opts, d.check opts = true
end Wheel
def choose (tape keys n b : Nat) : Path.Choices :=
  let v := field keys 200 b
  (List.range (v >>> 192)).map fun k =>
    let p := field v 24 k
    (p%256-1, field tape (4608*n) (p/256))
abbrev Group := Nat → Wheel
def Group.Sound (x : Group) (lo hi : Nat) := ∀ j, lo≤j → j<hi → (x j).Valid
def join (m : Nat) (a b : Group) : Group :=
  fun i => bif Nat.blt i m then a i else b i
theorem leaf {v : Wheel} (i k : Nat) (h : v.Valid) :
    Group.Sound (fun _ => v) i k := fun _ _ _ => h
theorem link {x y : Group} {l u : Nat} (m : Nat) (a : Group.Sound x l m) (b : Group.Sound y m u) :
    Group.Sound (join m x y) l u := by
  intro i s t
  unfold join
  cases h : Nat.blt i m
  · have g : m ≤ i := by
      by_cases z : i<m
      · have := Nat.blt_eq.mpr z
        simp [h] at this
      · omega
    exact b _ g t
  · exact a _ s (Nat.blt_eq.mp h)
end Orbit
end G16
end
