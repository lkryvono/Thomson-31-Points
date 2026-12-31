module
meta import T31Reader
public import T31.OptSelect
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1350000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild.SparseFee
noncomputable section

def qty (w x : Nat) : Nat :=
  let u := ones31 w
  let r := Nat.sub (Nat.lor x (Nat.shiftLeft u 31)) u
  Bool.rec (fast w x)
    (Nat.land u (Nat.shiftRight (Nat.lor x r) 31)) (Nat.beq (Nat.land x r) 0)

def creditFast (m : Nat) (find : Nat → Nat) (s : Ledger) : Ledger :=
  let hit := find (rawKey s.rest)
  let new := Nat.lor s.filled hit
  let fresh := Nat.xor s.filled new
  ⟨new, Nat.add s.due (Nat.mul (qty m fresh) (fee s.rest)), Nat.shiftRight s.rest 40⟩

def book (m : Nat) (find : Nat → Nat) (z : Nat) (n : Nat) :=
  Nat.rec (motive:=fun _ => Ledger) ⟨0,0,z⟩ (fun _ x => creditFast m find x) n

def budget (p : Packet) (b : Bus) (u act mark : Nat) :=
  let s := book (2*p.w) (Rise.query p b) p.slice p.size
  let inv := pad p.lg u + halves p.w s.due
  (p.active ^^^ s.filled) |||
    ((cut (pad p.lg act) (over (2*p.w) (restrict (2*p.w) inv) p.bound)) ^^^ mark)
def amount (t : Tables31) (a : Advice) (s : Run31) (z : Nat) (mark : Nat) :=
  let p := Memo.packet t a s
  budget p (Memo.bus p z) (Memo.funds p z) (mask31 (32*a.cuts)) mark
def row (t : Tables31) (a : Advice) (s : Run31) (z : Nat) :=
  let p := Memo.packet t a s
  (p.conflict ||| p.reject) ||| amount t a s z 0

end
end T31.Search.Packed.Wild.SparseFee
