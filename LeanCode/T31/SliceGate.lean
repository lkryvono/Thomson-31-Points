module
public import T31.RackWay
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane Production
def activeShift (b : Book) (i : Nat) :=
  Nat.beq (b i).shift 0 || Nat.beq (b i).shift 162
def Approaches (d : Issue) := Scope (activeShift d.b) 0 d.frames
end G16.Zone
end
