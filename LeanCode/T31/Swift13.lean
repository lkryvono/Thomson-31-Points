module
public import T31.PaneLink
@[expose] public section
noncomputable section
namespace G16.Pane.Frame
open G16.Box G16.Speed G16.Core.Roof
def same (u a b c x y z : Nat) (o w X Y Z : Nat) (j : Nat) :=
  Nat.beq (field o 16 (3*j)) a && Nat.beq (field o 16 (3*j+1)) b &&
  Nat.beq (field o 16 (3*j+2)) c && Nat.beq (G.get w j) u &&
  Nat.beq (G.get X j) x && Nat.beq (G.get Y j) y && Nat.beq (G.get Z j) z
def rapid (f : Frame) (s : Store) (n b i : Nat) :=
  value i fun i =>
  value (f.loc i) fun key =>
  Nat.beq key 4294967295 ||
    value (Nat.div key 10368) fun k =>
    value (Nat.mod (Nat.div key 8) 1296) fun j =>
    match s k with
    | ⟨r,o,w,x,y,z⟩ => Nat.blt k b && Nat.blt j r &&
      value (Nat.mod key 8) fun h =>
      let a := Nat.add (Nat.mod i 162) f.shift
      let v := Nat.add f.base (Nat.div i 162)
      let d := Nat.mod v n
      let c := Nat.div v n
      let U := G.get f.f i
      let A := G.get f.x i
      let D := G.get f.y i
      let C := G.get f.z i
      bif Nat.blt h 3 then
        bif Nat.beq h 0 then same U a d c A D C o w x y z j else
        bif Nat.beq h 1 then same U c a d C A D o w x y z j else same U d c a D C A o w x y z j
      else
        bif Nat.beq (h-3) 0 then same U a c d A C D o w x y z j else
        bif Nat.beq (h-3) 1 then same U c d a C D A o w x y z j else same U d a c D A C o w x y z j
def burst (f : Frame) (s : Store) (n b k m : Nat) :=
  Lanes.every (fun i => f.rapid s n b (Nat.add k i)) m
end G16.Pane.Frame
end
