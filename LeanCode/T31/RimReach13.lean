module
public import T31.ReachGate
public import T31.GapDeny
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane Deny G16.Speed T31 T31.One.Lane
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

/-- All information about a page needed by a transfer lookup. -/
structure Positioned (r : Roll) (n y z x page slot : Nat) : Prop where
  bound : page<r.frames
  localSlot : slot<972
  live : (r.b page).loc slot ≠ 4294967295
  pos : slot / 162 = (z*n+y)%6
  first : ((r.b page).get n slot).a = x
  next : ((r.b page).get n slot).b = y
  last : ((r.b page).get n slot).c = z
  bill : (r.b page).bill = r.bill (z*n+y)
  base : (r.b page).base+(z*n+y)%6=z*n+y

theorem marked {i n f : Nat} (h : Nat.land f (marks n) = 0)
    (b : n≤162) (t : i<n) : f.testBit (32*i+31) = false := by
  have a := List.all_eq_true.mp marker_ok n (List.mem_range.mpr (by omega))
  have p := List.all_eq_true.mp a i (List.mem_range.mpr t)
  change f &&& marks n = 0 at h
  have e := congrArg (fun w : Nat => w.testBit (32*i+31)) h
  simpa only [Nat.testBit_and,p,Bool.and_true,Nat.zero_testBit] using e

theorem clear_ref {f : Pane.Frame} {u k n i : Nat}
    (h : Nat.land (Nat.shiftRight f.refs (Nat.mul 32 u)) (marks n) = 0)
    (b : n≤162) (t : i<n) (e : u+i=k) : f.loc k ≠ 4294967295 := by
  have z : (f.refs >>> (32*u)).testBit (32*i+31)=false := marked h b t
  rw [Nat.testBit_shiftRight,show 32*u+(32*i+31)=32*k+31 by omega] at z
  intro g
  have c := congrArg (fun w : Nat => w.testBit 31) g
  change (((f.refs >>> (32*k)) &&& 4294967295).testBit 31) = true at c
  rw [Nat.testBit_and,Nat.testBit_shiftRight,z] at c
  contradiction

variable {g : Rail} {r : Roll} {y z x p l u : Nat}
theorem hit (a : live r (z*g.n+y) l u p=true) (ylt : y<g.n) (lo : l≤x) (hi : x<u) :
    ∃ slot, Positioned r g.n y z x p slot := by
  simp only [live,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,Nat.blt_eq] at a
  obtain ⟨⟨⟨⟨⟨hp,base⟩,le⟩,lt⟩,bill⟩,mark⟩ := a
  change u ≤ (r.b p).shift+162 at lt
  let j := (z*g.n+y)%6
  let f := r.b p
  let k := 162*j+(x-f.shift)
  have cut : x-f.shift<162 := by change x-(r.b p).shift<162;omega
  have div : k/162=j := by unfold k;omega
  have mod : k%162=x-f.shift := by unfold k;omega
  have key : f.base+k/162=z*g.n+y := by rw [div];exact base
  have le' : f.shift ≤ l := le
  refine ⟨k,hp,?_,?_,div,?_,?_,?_,bill,base⟩
  · have jlt : j<6 := Nat.mod_lt _ (by decide)
    unfold k;omega
  · apply clear_ref mark (show u-l≤162 by omega) (show x-l<u-l by omega)
    change 162*j+(l-f.shift)+(x-l)=k
    unfold k;omega
  · change k%162+f.shift=x;omega
  · change (f.base+k/162)%g.n=y
    rw [key,Nat.mul_comm z,Nat.mul_add_mod,Nat.mod_eq_of_lt ylt]
  · change (f.base+k/162)/g.n=z
    rw [key,Nat.mul_comm z,Nat.mul_add_div (by omega),Nat.div_eq_of_lt ylt,Nat.add_zero]
end G16.Zone
end
