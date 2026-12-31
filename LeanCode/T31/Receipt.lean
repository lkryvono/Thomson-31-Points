module
public import T31.Edges

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Cert
local infixl:65 " +! " => Nat.add
local infixl:70 " *! " => Nat.mul
local infixl:60 " =! " => Nat.beq
structure Tables where
  (kn C W T : Nat)
  (grid box axes ladder mesh span : Nat → Nat)
structure Face where
  (tp : TP) (vp : VP) (cp : CP) (ep : EP)
structure Receipt where
  (d : Data) (t : Tables) (faces : List Face)
noncomputable def piece (d : Data) (t : Tables) (i : Nat) (a : Face) :=
  edges d i a.tp a.vp a.cp a.ep t.mesh t.span &&
  points d i a.tp a.vp t.grid && charges d i a.tp a.cp t.box t.axes t.ladder && walk a.tp
noncomputable def pieces (d : Data) (t : Tables) : Nat → List Face → Bool
  | i,[] => i =! 58
  | i,a::as => piece d t i a && pieces d t (i +! 1) as
noncomputable def sumGoals : List Face → Nat
  | [] => 0
  | a::as => a.tp.goal +! sumGoals as
noncomputable def headOK (r : Receipt) :=
  let d := r.d
  common d && (d.kn =! r.t.kn) && (d.C =! r.t.C) && (d.W =! r.t.W) && (d.T =! r.t.T) &&
  Nat.blt (sumGoals r.faces +! d.debt) (58 *! off)
noncomputable def check (r : Receipt) := headOK r && pieces r.d r.t 0 r.faces
theorem join {x y : Bool} (hx : x = true) (hy : y = true) : (x && y) = true := by rw [hx,hy]; rfl
theorem each {d : Data} {t : Tables} {i : Nat} {a : Face} {as : List Face}
    (hx : piece d t i a = true) (hy : pieces d t (i+1) as = true) : pieces d t i (a::as) = true := by
  exact join hx hy
end Cert
