module
meta import T31Reader
public import T31.OptCache

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

namespace Memo
-- Keep the certificate unchanged. The proof can name three derived columns.
-- Every use of these columns rests on a kernel proof of all the equalities.
def image (p : Packet) :=
  let v := 32*p.w
  p.corrected 0 ||| ((p.corrected 2 ||| (p.amount <<< v)) <<< v)
def lo (p : Packet) (z : Nat) := readNat z 0 (32*p.w)
def hi (p : Packet) (z : Nat) := readNat z (32*p.w) (32*p.w)
def funds (p : Packet) (z : Nat) := z >>> (64*p.w)
def bus (p : Packet) (z : Nat) : Bus
 | 0 => lo p z
 | 1 => p.status 1
 | _ => hi p z
def verify (p : Packet) (z : Nat) :=
  (p.corrected 0 ^^^ lo p z) ||| (p.corrected 2 ^^^ hi p z) ||| (p.amount ^^^ funds p z)
def source (p : Packet) (b : Bus) (c : Nat) : Bus := fun j =>
  union 31 fun k => has p.active 5 (p.id c) k &&& repeatAt p.lg (b j) k
def dst (p : Packet) (b : Bus) (c : Nat) :=
  choose (p.want c) (deliver p.w 114 (p.link c) (source p b c)) (source p b c)
def tint (p : Packet) (b : Bus) (c : Nat) :=
  color p.active (source p b c) (dst p b c)
def palette (p : Packet) (b : Bus) := sorted p.all 6 (triple (tint p b))
def find (p : Packet) (b : Bus) (k : Nat) :=
  let r := palette p b
  Nat.land (Nat.land
    (select (has p.active 6 r.x) (digit k 0))
    (select (has p.active 6 r.y) (digit k 6)))
    (select (has p.active 6 r.z) (digit k 12))
def balance (p : Packet) (b : Bus) (u act : Nat) :=
  let s := p.done (find p b)
  let inv := pad p.lg u + halves p.w s.due
  (p.active ^^^ s.filled) |||
    cut (pad p.lg act) (over (2*p.w) (restrict (2*p.w) inv) p.bound)

theorem agree {p : Packet} {z : Nat} (h : verify p z=0) :
    bus p z=p.corrected ∧ funds p z=p.amount := by
  have x := xorMatch (leftZero (leftZero h))
  have y := xorMatch (rightZero (leftZero h))
  refine ⟨?_,(xorMatch (rightZero h)).symm⟩
  funext j
  rcases j with _|(_|j)
  · rw [bus,←x]
  · rw [bus,Packet.corrected]
  · rw [bus,←y,Packet.corrected,Packet.corrected] <;> omega

def method (a : Advice) : Method := {cached with cap:=a.lg}
def packet (t : Tables31) (a : Advice) (s : Run31) := tile (method a) t a s 0

def check (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (s : Run31) (z : Nat) :=
  let p := packet t a s
  (Star.billEnd t b d s ||| routing (method a) a s) |||
  (((p.size ^^^ a.size) ||| (p.slice ^^^ a.rows)) ||| ((p.fault ||| p.malformed) ||| verify p z))

def account (t : Tables31) (a : Advice) (s : Run31) (z : Nat) :=
  let p := packet t a s
  balance p (bus p z) (funds p z) (mask31 (32*a.cuts))

theorem checked (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (s : Run31) (z : Nat)
    (u : check t b d a s z=0) (v : account t a s z=0) :
    close (method a) t b d a s=0 := by
  let m := method a
  let p := packet t a s
  have np : pieces m a=1 := by simp [pieces,m,method,windowLg]
  have active : (moved a s).active=mask31 (32*a.cuts) :=
    xorMatch (rightZero (leftZero (rightZero (leftZero u))))
  have act : p.maps.active=mask31 (32*a.cuts) := by
    change (moved a s).active >>> (32*(0*span m a))=_
    simpa using active
  have vv : balance p (bus p z) (funds p z) (mask31 (32*a.cuts))=0 := v
  obtain ⟨h,f⟩ := agree (p:=p) (z:=z) (rightZero (rightZero (rightZero u)))
  rw [h,f,←act] at vv
  have single : oneBill m t a s 0=0 := by
    apply Nat.or_eq_zero_iff.mpr
    refine ⟨leftZero (rightZero u),?_⟩
    change ((p.fault ||| p.malformed) ||| balance p p.corrected p.amount p.maps.active)=0
    exact Nat.or_eq_zero_iff.mpr ⟨leftZero (rightZero (rightZero u)),vv⟩
  unfold close pay
  rw [np]
  exact Nat.or_eq_zero_iff.mpr ⟨leftZero (leftZero u),Nat.or_eq_zero_iff.mpr
    ⟨rightZero (leftZero u),Nat.or_eq_zero_iff.mpr ⟨(rfl : (0:Nat)=0),single⟩⟩⟩
end Memo

end
end T31.Search.Packed.Wild
