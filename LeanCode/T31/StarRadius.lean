module
meta import T31Reader
public import T31.StarMask

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 130000
set_option maxRecDepth 1500
namespace T31.Search.Packed.Star
noncomputable section
variable (t : Tables31) (s : State31) (w r f g v h u : Nat)
theorem priceAt :
    (rootBill t s ⟨w,ones31 w,r,f,g,v⟩ ⟨h,0⟩ u).key=(instanceOf t s w r f g v h).query u := by
  rw [liftRoot,param,converted]
theorem generalKey (x : Star31) (o : x.one=ones31 x.width) :
    (rootBill t s x ⟨h,0⟩ u).key=(Job.mk t s x h).query u := by
  cases x with
  | mk w z r f g v =>
    change z=ones31 w at o
    subst z
    exact priceAt t s w r f g v h u
theorem priceKey (b : Size31) (d : Data31) :
    (rootBill t (spreadStars s b) (billInputs b d) ⟨s.active,0⟩ u).key =
      (input t b d s).query u :=
  generalKey t (spreadStars s b) s.active u (billInputs b d) rfl

def payment (t : Tables31) (b : Size31) (d : Data31) (run : Run31) :=
  let p := grouped run b d
  rootBill t (spreadStars p b) (billInputs b d) ⟨p.active,0⟩ (radius t)

theorem highRoot (b : Size31) (d : Data31) (run : Run31)
    (pf : Profile t) (hi : 0<t.d8 ∨ 0<t.d7) : payment t b d run = price31 t b d run := by
  have sm := pf.single
  have e : radius t = Nat.add (Nat.mul t.d8 256) 255 := by
    rcases (show t.d8=0 ∨ t.d8=1 by omega) with z|z
    · simp [radius,rootDegree,z,show t.d7>0 by omega]
    · simp [radius,rootDegree,z]
  unfold payment
  rw [e,old]
  rfl
end
end T31.Search.Packed.Star
