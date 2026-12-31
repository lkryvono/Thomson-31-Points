module
meta import T31Reader
public import T31.OptMemo
public import T31.OptUnlock

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

namespace Memo

def gate (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (out : Nat → Nat)
    (code : Nat) (s : Run31) (z : Nat) :=
  check t b d a s z ||| checkRows (method a) a s out code

def settle (p : Packet) (b : Bus) (u act mark : Nat) :=
  let s := p.done (find p b)
  let inv := pad p.lg u + halves p.w s.due
  (p.active ^^^ s.filled) |||
    ((cut (pad p.lg act) (over (2*p.w) (restrict (2*p.w) inv) p.bound)) ^^^ mark)
def pending (t : Tables31) (a : Advice) (out : Nat → Nat) (s : Run31) (z : Nat) :=
  let p := packet t a s
  settle p (bus p z) (funds p z) (mask31 (32*a.cuts)) (out 0)

theorem split (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (out : Nat → Nat)
    (code : Nat) (s : Run31) (z : Nat)
    (up : gate t b d a out code s z=0) (v : pending t a out s z=0) :
    splitCheck (method a) t b d a out code s=0 := by
  let m := method a
  let p := packet t a s
  have u : check t b d a s z=0 := leftZero up
  have np : pieces m a=1 := by simp [pieces,m,method,windowLg]
  have active : (moved a s).active=mask31 (32*a.cuts) :=
    xorMatch (rightZero (leftZero (rightZero (leftZero u))))
  have act : p.maps.active=mask31 (32*a.cuts) := by
    change (moved a s).active >>> (32*(0*span m a))=_
    simpa using active
  have vv : settle p (bus p z) (funds p z) (mask31 (32*a.cuts)) (out 0)=0 := v
  obtain ⟨h,f⟩ := agree (p:=p) (z:=z) (rightZero (rightZero (rightZero u)))
  rw [h,f,←act] at vv
  have single : oneExcept m t a s out 0=0 := by
    apply Nat.or_eq_zero_iff.mpr
    refine ⟨leftZero (rightZero u),?_⟩
    change ((p.fault ||| p.malformed) ||| settle p p.corrected p.amount p.maps.active (out 0))=0
    exact Nat.or_eq_zero_iff.mpr ⟨leftZero (rightZero (rightZero u)),vv⟩
  apply Nat.or_eq_zero_iff.mpr
  refine ⟨?_,rightZero up⟩
  unfold payExcept
  rw [np]
  exact Nat.or_eq_zero_iff.mpr ⟨leftZero (leftZero u),Nat.or_eq_zero_iff.mpr
    ⟨rightZero (leftZero u),Nat.or_eq_zero_iff.mpr ⟨(rfl : (0:Nat)=0),single⟩⟩⟩
end Memo

end
end T31.Search.Packed.Wild
