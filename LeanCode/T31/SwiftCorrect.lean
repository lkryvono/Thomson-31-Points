module
public import T31.Swift13
@[expose] public section
noncomputable section
namespace G16.Pane.Frame
open G16.Box G16.Speed G16.Core.Roof
set_option maxHeartbeats 600000
theorem arrange (U a d c A D C h o w x y z j r : Nat) :
    (bif Nat.blt h 3 then
        bif Nat.beq h 0 then same U a d c A D C o w x y z j else
        bif Nat.beq h 1 then same U c a d C A D o w x y z j else same U d c a D C A o w x y z j
      else
        bif Nat.beq (h-3) 0 then same U a c d A C D o w x y z j else
        bif Nat.beq (h-3) 1 then same U c d a C D A o w x y z j else same U d a c D A C o w x y z j) =
       Spot.same ⟨a,d,c,U,A,D,C⟩ (((Tile.mk r o w x y z).get j).perm h) := by
  unfold Spot.perm Spot.turn
  cases t : Nat.blt h 3
  · cases e : Nat.beq (h-3) 0 <;> cases b : Nat.beq (h-3) 1 <;>
      simp only [cond_false,cond_true,same,Tile.get,Tile.axis,Spot.same,Spot.flip,Spot.spin,
        Nat.add_zero] <;> apply Bool.eq_iff_iff.mpr <;> simp only [Bool.and_eq_true,Nat.beq_eq] <;> grind only
  · cases e : Nat.beq h 0 <;> cases b : Nat.beq h 1 <;>
      simp only [cond_false,cond_true,same,Tile.get,Tile.axis,Spot.same,Spot.spin,
        Nat.add_zero] <;> apply Bool.eq_iff_iff.mpr <;> simp only [Bool.and_eq_true,Nat.beq_eq] <;> grind only
theorem rapid_right (f : Frame) (s : Store) (n b i : Nat) :
    f.rapid s n b i = f.test s n b i := by
  have v (x : Nat) (g : Nat → Bool) : value x g = g x := by cases x <;> rfl
  simp only [rapid,test,v]
  generalize f.loc i = j
  change (_ || (match s (j/10368) with | ⟨_,_,_,_,_,_⟩ => _)) = _
  cases s (j / 10368) with
  | mk r o w x y z =>
    simp only [v]
    exact congrArg (fun t => Nat.beq j 4294967295 ||
       (Nat.blt (j/10368) b && Nat.blt (j/8%1296) r && t))
      (arrange (G.get f.f i) (i%162+f.shift) ((f.base+i/162)%n) ((f.base+i/162)/n)
        (G.get f.x i) (G.get f.y i) (G.get f.z i) (j%8) o w x y z (j/8%1296) r)
theorem burst_sound (f : Frame) (s : Store) (n b k m : Nat) (h : f.burst s n b k m = true) :
    f.scan s n b k m = true := by
  simp only [burst,rapid_right] at h
  exact h
end G16.Pane.Frame
end
