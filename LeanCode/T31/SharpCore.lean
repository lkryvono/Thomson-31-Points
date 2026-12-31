module
public import T31.Gate13
public import T31.RedArc
@[expose] public section
noncomputable section
namespace G16
open Speed
namespace Fix.G13
namespace Row
variable (p : Row)
def sharp (x y z d u l : Nat) :=
  let a := point x
  let b := point y
  let c := point z
  let g := gram a b c
  let t := val x y z
  (g.ok && roots g.i d u && Nat.blt 0 d) &&
  (t.ok && Nat.ble (Nat.add (Nat.sub C G.H) (Nat.add l p.f)) t.code) &&
  (Red.ang a b c d u p.x && Red.ang b a c d u p.y && Red.ang c a b d u p.z)
end Row
def sharpVerify (x y z W H : Nat) (p : Row) :=
  let d := at64 H 2
  let u := at64 H 3
  let g := grams (box x) (box y) (box z)
  let D := denom d u
  (g.ok && roots g.i d u) &&
  ((curve x y z g D W).ok && (curve y z x g D W).ok && (curve z x y g D W).ok) &&
  p.sharp x y z (at64 H 0) (at64 H 1) (total x y z g D W)

end Fix.G13
namespace Core.Roof
open Fix Fix.G13
variable (r : Roof)
def sharpFast (t : Nat) :=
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
  bif Nat.beq i 65535 then sharpVerify x y z r.geom.W H p
  else value (r.cells i) fun q =>
    Nat.blt i r.size && r.agrees q 0 a && r.agrees q 1 b && r.agrees q 2 c &&
    p.sharp x y z (at64 H 0) (at64 H 1) (sumLoss x y z (q >>> 152))
def sharpChunk (k n : Nat) := Lanes.every (fun i => r.sharpFast (k+i)) n

end Core.Roof
theorem Core.Roof.sharpStitch (r : Core.Roof) (k n m : Nat) (eq : k+n=m)
    (l : r.sharpChunk 0 k = true) (h : r.sharpChunk k n = true) : r.sharpChunk 0 m = true := by
  subst m
  induction n with
  | zero => exact l
  | succ n ih =>
    simp only [sharpChunk,Lanes.every,Bool.and_eq_true] at h ⊢
    exact ⟨ih h.1,by rw [Nat.zero_add]; exact h.2⟩

end G16
