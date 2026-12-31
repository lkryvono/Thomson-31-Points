module
public import T31.Match31

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Sorted.Roof
open Speed Fix Fix.G13
noncomputable section

def value (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive:=fun _ => Bool) (f 0) (fun k _ => f (Nat.succ k)) n
theorem value_eq (n : ℕ) (f : ℕ → Bool) : value n f = f n := by cases n <;> rfl
variable (r : Roof)
def fast (t : ℕ) :=
  value t fun t =>
  value (r.slot t) fun i =>
  value (r.first t) fun a =>
  value (r.next t) fun b =>
  value (r.last t) fun c =>
  value (r.knot a) fun x =>
  value (r.knot b) fun y =>
  value (r.knot c) fun z =>
  value (field r.geom.hints 256 t) fun H =>
  let p := row r.geom t
  bif Nat.beq i 65535 then verify x y z r.geom.W H p
  else value (r.cells i) fun q =>
    Nat.blt i r.size && r.agrees q 0 a && r.agrees q 1 b && r.agrees q 2 c &&
    p.check x y z (at64 H 0) (at64 H 1) (sumLoss x y z (q >>> 152))
theorem fast_eq (t : ℕ) : r.fast t = r.test t := by
  simp only [fast,value_eq,test,below,G13.test,knot]

def chunk (k n : ℕ) := Lanes.every (fun i => r.fast (k+i)) n
theorem same (k n : ℕ) : r.chunk k n = r.group k n := by
  simp only [chunk,group,fast_eq]
end
end T31.Sorted.Roof

-- The local theorem audit includes private lemmas.
