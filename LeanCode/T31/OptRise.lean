module
meta import T31Reader
public import T31.OptMixed

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

namespace Rise
-- The kernel must inspect the discriminant of the recursor before it
-- can apply f. The branch ignores the recursive value.
def pick (f : Nat → Nat) (i : Nat) : Nat :=
  Nat.rec (motive:=fun _ => Nat) (f 0) (fun k _ => f (Nat.succ k)) i

theorem pickEq (f : Nat → Nat) (i : Nat) : pick f i=f i := by
  cases i <;> rfl

def read6 (k j : Nat) := Nat.land (Nat.shiftRight k j) 63
theorem bit6 (k j : Nat) : read6 k j=digit k j := rfl
def query (p : Packet) (b : Bus) (k : Nat) :=
  let r := Memo.palette p b
  Nat.land (Nat.land
    (pick (has p.active 6 r.x) (read6 k 0))
    (pick (has p.active 6 r.y) (read6 k 6)))
    (pick (has p.active 6 r.z) (read6 k 12))

theorem queryEq (p : Packet) (b : Bus) : query p b=Memo.find p b := by
  funext k
  have sm (j : Nat) : digit k j<2^6 := readSmall _ _ _
  simp only [query,Memo.find,bit6,pickEq,selectEq _ _ (sm _)]

def balance (p : Packet) (b : Bus) (u act mark : Nat) :=
  let s := p.done (query p b)
  let inv := pad p.lg u + halves p.w s.due
  (p.active ^^^ s.filled) |||
    ((cut (pad p.lg act) (over (2*p.w) (restrict (2*p.w) inv) p.bound)) ^^^ mark)
def account (t : Tables31) (a : Advice) (s : Run31) (z : Nat) (mark : Nat) :=
  let p := Memo.packet t a s
  balance p (Memo.bus p z) (Memo.funds p z) (mask31 (32*a.cuts)) mark

theorem exactBill (p : Packet) (b : Bus) (u act mark : Nat) :
    balance p b u act mark=Memo.settle p b u act mark := by
  simp only [balance,Memo.settle,queryEq]

theorem paid (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (s : Run31) (z : Nat)
    (u : Memo.check t b d a s z=0) (v : account t a s z 0=0) :
    close (Memo.method a) t b d a s=0 := by
  apply Memo.checked t b d a s z u
  simpa only [account,exactBill,Memo.settle,Nat.xor_zero,Memo.account,Memo.balance] using v

theorem mixed (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (out : Nat → Nat)
    (code : Nat) (s : Run31) (z : Nat)
    (u : Memo.gate t b d a out code s z=0) (v : account t a s z (out 0)=0) :
    splitCheck (Memo.method a) t b d a out code s=0 := by
  apply Memo.split t b d a out code s z u
  simpa only [account,exactBill,Memo.pending] using v
end Rise

end
end T31.Search.Packed.Wild
