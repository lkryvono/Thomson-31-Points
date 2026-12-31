module
public import T31.FrameG
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
variable {Y : Config} {A : Faceted Y} {i j k : T31.Label} {v : ℕ → T31.Label} {r : Bool}

theorem Tour.frame (g : Ready31 A) (t : Tour A i v r)
    (per : ∀ j, v (j % deg A i) = v j) (h : ℕ) :
    Frame A i (v (h+deg A i-1)) (v h) (v (h+1)) (v (h+2)) r := by
  have n : 4 ≤ deg A i := g.four i
  have prev := t.face (h+deg A i-1)
  have cycle : v (h+deg A i) = v h := by
    conv_lhs => rw [← per, Nat.add_mod_right,per]
  simp only [start,finish,show h+deg A i-1+1=h+deg A i by omega,cycle] at prev
  have this := t.face h
  have after := t.face (h+1)
  cases r
  · have eq : A.atlas.turn (v h) i = v (h+1) := this
    have e : A.atlas.Tri (v h) i (v (h+1)) := eq ▸ Rims.step g (t.edge h)
    have ep : A.atlas.turn (v (h+deg A i-1)) i = v h := prev
    have u : A.atlas.Tri (v (h+deg A i-1)) i (v h) :=
      ep ▸ Rims.step g (t.edge (h+deg A i-1))
    exact ⟨e,u.rot.a.next,after⟩
  · have eq : A.atlas.turn (v (h+1)) i = v h := this
    have e : A.atlas.Tri (v (h+1)) i (v h) := eq ▸ Rims.step g (t.edge (h+1))
    have ea : A.atlas.turn (v (h+2)) i = v (h+1) := after
    have u : A.atlas.Tri (v (h+2)) i (v (h+1)) := ea ▸ Rims.step g (t.edge (h+2))
    exact ⟨e,prev,u.rot.a.next⟩

theorem Tour.locate (t : Tour A i v r) (z : A.atlas.Tri j i k) :
    ∃ b < deg A i, start v r b = j ∧ finish v r b = k := by
  have m : j ∈ A.neighbors i := by
    apply (A.neighbor_iff ..).mpr
    exact (A.mask_sym ..).trans z.a.edge
  have e := t.faceSum (fun u => if u=j then 1 else 0)
  rw [sum_ite_eq' _ j,if_pos m] at e
  by_contra! h
  have all (b : ℕ) (hb : b ∈ range (deg A i)) : start v r b ≠ j := by
    intro w
    have n := t.face b
    rw [w,z.a.next] at n
    exact h b (mem_range.mp hb) w n.symm
  have zero := sum_eq_zero (s:=range (deg A i))
    (f:=fun h => if start v r h=j then (1:ℝ) else 0) (fun b hb => if_neg (all b hb))
  exact one_ne_zero (e.trans zero)

def scale (size i sum rare : ℕ) :=
  let n := i+4
  let z := min 2 (sum+1-(n+n/2))
  bif Nat.beq i 4 then 24 else
    bif Nat.beq size 4 then 3*i+z else 6*i+z+(bif Nat.beq rare 0 then 0 else 3)
def tint (size : ℕ) (A : Faceted Y) (i : T31.Label) :=
  scale size (color A i) (∑ j ∈ A.neighbors i, color A j)
    (∑ j ∈ A.neighbors i, mark (color A j))

theorem Tour.nsum (h : Tour A i v r) (g : T31.Label → ℕ) :
    ∑ y ∈ A.neighbors i, g y = ∑ t ∈ range (deg A i), g (v t) := by
  exact_mod_cast h.spokeSum (fun y => (g y:ℝ))
end G16.Bridge
end
