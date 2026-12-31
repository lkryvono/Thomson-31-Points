module
public import T31.TwoPlane
@[expose] public section
namespace T31.Two

/-- Each vertical strip can have its own grid of chord lengths. -/
structure Strip where
  rows : List Nat
  cols : List Nat
  multipliers : List (List (Nat × Nat × Nat))

def strips (D : Node) : Nat → List Strip → Bool
  | start, [] => Nat.ble (lastN D.xc D.xl) start
  | start, s :: rest =>
    Nat.ble (lastN D.rc D.rl) (lastN D.rc s.rows) &&
      (partOK {D with rl := s.rows} start s.cols s.multipliers &&
        strips D (lastN start s.cols) rest)

def stripOK (D : Node) (ss : List Strip) : Bool :=
  geoOK D && ((freeQ D).2 && strips D D.xc ss)
end T31.Two
