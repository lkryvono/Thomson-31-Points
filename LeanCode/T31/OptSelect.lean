module
meta import T31Reader
public import T31.OptRise
public import T31.OptJoint

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

def jump (p : Packet) := Rise.query p p.corrected
theorem jumpExact (p : Packet) : Exact p (jump p) := by
  rw [jump,Rise.queryEq]
  exact cachedExact p
def indexed : Method := ⟨11,jump,jumpExact⟩
theorem afterAccount (t : Tables31) (a : Advice) (s : Run31) (z : Nat)
    (h : Rise.account t a s z 0=0) :
    Memo.account t a s z=0 := by
  simpa only [Rise.account,Rise.exactBill,Memo.settle,Nat.xor_zero,Memo.account,Memo.balance] using h
def jointBill (t : Tables31) (a : Advice) (s : Run31) (z : Nat) :=
  let p := Memo.packet t a s
  (p.conflict ||| p.reject) ||| Rise.account t a s z 0

theorem settledTogether (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (s : Run31) (z : Nat)
    (u : Joint.before t b d a s z=0)
    (v : jointBill t a s z=0) :
    close (Memo.method a) t b d a s=0 :=
  Joint.finished _ _ _ _ _ _ u (Nat.or_eq_zero_iff.mpr ⟨leftZero v,
    afterAccount _ _ _ _ (rightZero v)⟩)

end
end T31.Search.Packed.Wild
