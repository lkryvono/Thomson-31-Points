module
public import T31.Hint11
public import T31.GeoAxis10
@[expose] public section
noncomputable section
namespace T31.Node.Red
open T31.One Lane Lane.Fix Cert T31.Face Est Record Node10
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
def checkKnots (d : Data) := every (fun k => Nat.beq (geometry d k) (kn k)) 23
theorem knots_ok {d : Data} (h : checkKnots d = true) : Knots d :=
  fun i b => Nat.eq_of_beq_eq_true (each h i (by omega))
def select3 (a b c d e f g h i j : Tree3) (x y z : ℕ) :=
  let v := 9*x + 3*y + z
  bif Nat.beq v 0 then a else bif Nat.beq v 1 then b else bif Nat.beq v 2 then c else
  bif Nat.beq v 4 then d else bif Nat.beq v 5 then e else bif Nat.beq v 8 then f else
  bif Nat.beq v 13 then g else bif Nat.beq v 14 then h else bif Nat.beq v 17 then i else
  bif Nat.beq v 26 then j else .nil
theorem select3_ok {d : Data} {a b c d' e f g h i j : Tree3}
    (A : Checked3 (GeoSpec10 d) ⟨0,0,0,0⟩ a)
    (B : Checked3 (GeoSpec10 d) ⟨0,0,0,1⟩ b)
    (C : Checked3 (GeoSpec10 d) ⟨0,0,0,2⟩ c)
    (D : Checked3 (GeoSpec10 d) ⟨0,0,1,1⟩ d')
    (E : Checked3 (GeoSpec10 d) ⟨0,0,1,2⟩ e)
    (F : Checked3 (GeoSpec10 d) ⟨0,0,2,2⟩ f)
    (G : Checked3 (GeoSpec10 d) ⟨0,1,1,1⟩ g)
    (H : Checked3 (GeoSpec10 d) ⟨0,1,1,2⟩ h)
    (I : Checked3 (GeoSpec10 d) ⟨0,1,2,2⟩ i)
    (J : Checked3 (GeoSpec10 d) ⟨0,2,2,2⟩ j) :
    Universal11 d (select3 a b c d' e f g h i j) := by
  intro x y z xy yz bd
  rcases (show x=0 ∨ x=1 ∨ x=2 by omega) with rfl|rfl|rfl <;>
    rcases (show y=0 ∨ y=1 ∨ y=2 by omega) with rfl|rfl|rfl <;>
    rcases (show z=0 ∨ z=1 ∨ z=2 by omega) with rfl|rfl|rfl <;>
    first | omega | exact A | exact B | exact C | exact D | exact E | exact F | exact G | exact H | exact I | exact J
end T31.Node.Red
end
