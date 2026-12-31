module
public import T31.TiltClose
public import T31.RedPoint
public import T31.RedArcProof
@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace T31.Fix
open Speed
open Face (Branch Jet Δ Δ_rot Δ_swap)
theorem sharp_point {n l m V : ℕ}
    (ok : G16.Red.point ⟨n,l,m,V⟩ = true) :
    Lanes.roomWord V = true ∧ Lanes.Tilt.soundV n l m V := by
  simp only [G16.Red.point,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at ok
  obtain ⟨⟨⟨rm,⟨e,g⟩,h⟩,p,q⟩,⟨ab,ba⟩,ca⟩ := ok
  refine ⟨rm,?_⟩
  intro i j k r s t X Y Z x y z hx hy hz a b c
  have E := roots_sound (x.good.gram y.good z.good) e g
  have G : Root (at64 V 0) (at64 V 1) (Δ (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t)) :=
    ⟨E.1,h,E.2⟩
  have f := amt_le ((mono q).trans (x.fcode y z p))
  refine ⟨f,a,b,c,sharp_angle_le x.good y.good z.good hy hz G ab,?_,
    sharp_angle_le z.good x.good y.good hx hy G.cab ca⟩
  rw [Face.angle_swap]
  exact sharp_angle_le y.good x.good z.good hx hz G.bac ba
end T31.Fix
namespace T31.Trial.Tape
open Lanes Axes
theorem representative {d : Tape} {t : Unit} {b j : ℕ} (hb : b<8) (hj : j<3)
    (u : d.found t 0 j = true) (v : d.found t 7 j = true) :
    ∃ k<d.dim, Segment.same ⟨t.cell j,t.a,b,j⟩ (d.pool k) = true := by
  have aux {w : ℕ} (hw : w<8) (eq : lowerIndex b j = lowerIndex w j) (p : d.found t w j = true) :
      ∃ k<d.dim, Segment.same ⟨t.cell j,t.a,b,j⟩ (d.pool k) = true := by
    rw [found,Bool.and_eq_true,Nat.blt_eq] at p
    refine ⟨_,p.1,?_⟩
    have e : Nat.beq b 8 = false := Bool.eq_false_iff.mpr (fun x => by rw [Nat.beq_eq] at x; omega)
    have g : Nat.beq w 8 = false := Bool.eq_false_iff.mpr (fun x => by rw [Nat.beq_eq] at x; omega)
    simpa only [Segment.same,Segment.left,Segment.right,Segment.cell,Axes.mid,strip,
      upperIndex,e,g,Bool.false_eq_true,↓reduceIte,eq] using p.2
  have h : lowerIndex b j = lowerIndex 0 j ∨ lowerIndex b j = lowerIndex 7 j := by
    exact (show ∀ x : Fin 8, ∀ y : Fin 3, lowerIndex x y = lowerIndex 0 y ∨
      lowerIndex x y = lowerIndex 7 y by decide +kernel) ⟨b,hb⟩ ⟨j,hj⟩
  exact h.elim (fun e => aux (by decide : 0<8) e u) (fun e => aux (by decide : 7<8) e v)
end T31.Trial.Tape
namespace G16.Red
theorem points_ok : soundPoint point := fun _ h => T31.Fix.sharp_point h
theorem lookup_ok : soundRead fastLookup := by
  intro d i h t r b u
  change (d.atId i).reject = false at r
  change (if (d.atId i).split then b<8 else b=8) at u
  simp only [fastLookup,r,Bool.false_eq_true,↓reduceIte,every_eq] at h
  split at h
  · rename_i e
    rw [if_pos e] at u
    intro j hj
    have p := T31.Lanes.all_true h j hj
    rw [Bool.and_eq_true] at p
    exact T31.Trial.Tape.representative u hj p.1 p.2
  · rename_i e
    rw [if_neg e] at u
    subst b
    exact found h
theorem done {s : Trial.Program} {c : T31.Axes.Source} (h : Full fastLookup point s)
    (t : s.Certified c) : s.stock.Proven c s.f := complete lookup_ok points_ok h t
end G16.Red
