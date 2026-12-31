module
public import T31.Goals
@[expose] public section
noncomputable section
namespace G16.Bridge.Markets
set_option Elab.async false
def query (seek : Nat → Nat) (l j k z : Nat) :=
  let b := Nat.add (Nat.mul (Nat.add (Nat.mul l 5) j) 5) k
  Nat.land (Nat.shiftRight (seek b) (Nat.mul z 16)) 65535
def encode (u p q : Nat) (r : Bool) :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul u 8) p) 8) q) 2) (bif r then 1 else 0)
def request (seek row : Nat → Nat) (l p j k q z n : Nat) :=
  let r := Nat.blt k j || (Nat.beq k j && Nat.blt q p)
  let a := bif r then query seek l k j z else query seek l j k z
  Nat.blt z 256 && Nat.blt 0 a &&
    Nat.beq (row n) (encode (Nat.sub a 1) (bif r then q else p) (bif r then p else q) r)
end G16.Bridge.Markets
end
