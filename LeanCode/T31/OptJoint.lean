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

namespace Joint
-- Defer swap validation until the proof that also uses the swap masks.
def before (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (s : Run31) (z : Nat) :=
  let p := Memo.packet t a s
  (Star.billEnd t b d s ||| routing (Memo.method a) a s) |||
  (((p.size ^^^ a.size) ||| (p.slice ^^^ a.rows)) |||
   (((p.guard ||| p.overdraw ||| p.edges) ||| p.malformed) ||| Memo.verify p z))
def after (t : Tables31) (a : Advice) (s : Run31) (z : Nat) :=
  let p := Memo.packet t a s
  (p.conflict ||| p.reject) ||| Memo.account t a s z

theorem restoreCheck (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (s : Run31) (z : Nat)
    (u : before t b d a s z=0)
    (v : (Memo.packet t a s).conflict ||| (Memo.packet t a s).reject=0) :
    Memo.check t b d a s z=0 := by
  simp only [before, Nat.or_eq_zero_iff] at u
  obtain ⟨entry,h,⟨⟨⟨g,f⟩,e⟩,limit⟩,z⟩ := u
  obtain ⟨c,r⟩ := Nat.or_eq_zero_iff.mp v
  simp only [Memo.check,Packet.fault,Nat.or_eq_zero_iff]
  exact ⟨entry,h,⟨⟨⟨⟨⟨g,f⟩,r⟩,e⟩,c⟩,limit⟩,z⟩

theorem finished (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (s : Run31) (z : Nat)
    (u : before t b d a s z=0)
    (v : after t a s z=0) :
    close (Memo.method a) t b d a s=0 :=
  Memo.checked t b d a s z (restoreCheck _ _ _ _ _ _ u (leftZero v)) (rightZero v)
end Joint

end
end T31.Search.Packed.Wild
