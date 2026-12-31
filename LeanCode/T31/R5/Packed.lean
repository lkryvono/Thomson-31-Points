module
public import T31.R5.Finish
public import T31.Certificates.Ball.RData
import all T31.Certificates.Ball.RData

@[expose] public section

/-! P25 for the packed upper triangle of a one-hull packet. -/
namespace T31.Ball.Cert.Packed
noncomputable section
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

def pid (i j : Nat) := bif Nat.ble i j then Nat.add (Nat.div (Nat.mul j (Nat.add j 1)) 2) i
    else Nat.add (Nat.div (Nat.mul i (Nat.add i 1)) 2) j
def at40 (z k : Nat) := Nat.land (Nat.shiftRight z (Nat.mul 40 k)) (Nat.pred (Nat.shiftLeft 1 40))
def windows (w : Nat) : Windows :=
  ⟨fun i j => at40 w (2*pid i j), fun i j => at40 w (2*pid i j+1)⟩
def entry (c : Nat) (i j : I) := (at40 c (pid i j) : ℤ) - 100000000000

def bound (k : Fin 3) (l : Labels) (w c t : Nat) : Bool :=
  checkGuard (windows w) (Audit.db k).W l (t+80) (Audit.db k).v &&
  Orbit.allF fun i : I => Orbit.allF fun j : I =>
    (!(i < j)) || (entry c i j == Orbit.gramInt (l.p i) (l.p j))

def dist (c : Nat) (Y : Config 31) : ℝ :=
  pairSum fun i j => (⟪Y i, Y j⟫ - (entry c i j : ℝ)/10^11)^2

theorem dist_eq {k : Fin 3} {l : Labels} {w c t : Nat}
    (ok : bound k l w c t = true) (Y : Config 31) : dist c Y = roundedGram l.p Y := by
  obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp ok
  unfold dist roundedGram pairSum
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i ij
    have e := Orbit.allF_spec (Orbit.allF_spec h i) j
    simp only [ij, decide_true, Bool.not_true, Bool.false_or, beq_iff_eq] at e
    simp only [e]
  · rfl

theorem exterior {k : Fin 3} {l : Labels} {w c t : Nat}
    (fam : Family (Audit.db k)) (ok : bound k l w c t = true)
    {d : Thomson31.Parameters} (hd : Thomson31.IsReference d)
    {Y : Config 31} (hy : Thomson31.IsConfiguration Y) (sy : Thomson31.Stationary Y)
    (le : Thomson31.E Y ≤ Thomson31.E (Thomson31.X d)) (hb : Contains (windows w) Y)
    (neq : ¬ Thomson31.Congruent Y (Thomson31.X d)) : t/(10:ℝ)^11 < dist c Y := by
  obtain ⟨_,v,b⟩ := fam hd
  have g : checkGuard (windows w) (Audit.db k).W l (t+80) (Audit.db k).v = true :=
    (Bool.and_eq_true_iff.mp ok).1
  have z := guarded_exterior hd v b g hy sy le hb neq
  rw [dist_eq ok]
  push_cast at z
  simpa only [add_sub_cancel_right] using z

end
end T31.Ball.Cert.Packed
