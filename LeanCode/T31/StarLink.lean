module
meta import T31Reader
public import T31.VBill

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

theorem linked (t : Tables31) (s : State31) (x : Star31) (p : Move31) :
    smoothBill t s x p = variableBill t s x p (nat_lit 4294967295) := by kernel_rfl

theorem billRel (t : Tables31) (b : Size31) (d : Data31) (s : State31) :
    (computeBill t b d s).bad = (input t b d s).err ∧
    (computeBill t b d s).key = (input t b d s).key := by
  unfold computeBill
  rw [smoothPrice,linked]
  let x := billInputs b d
  let a := input t b d s
  exact ⟨(errorNet t (spreadStars s b) b.terms x.todo x.first x.second x.fee _ _).trans (viaErr a),
    (keyNet t (spreadStars s b) b.terms x.todo x.first x.second x.fee _ _).trans (viaKey a)⟩
end
end T31.Search.Packed.Star
