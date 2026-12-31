module
public import T31.Duty17

@[expose] public section
set_option maxHeartbeats 1500000
namespace T31.Slip
open CAP
noncomputable section

/-- The recursor normalizes each repeated address or record once. -/
def pin (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive:=fun _ => Bool) (f 0) (fun k _ => f (Nat.succ k)) n
theorem pin_eq (n : ℕ) (f : ℕ → Bool) : pin n f = f n := by cases n <;> rfl
def localCheck (s : Folded) (d x ref rot price : ℕ) :=
  match s.words[ref/128]? with
  | none => false
  | some z =>
    pin (Speed.field z.1 200 (ref%128)) fun w =>
      Nat.blt (ref%128) z.2 && Nat.beq (center w) d && Nat.beq (charge w) price &&
        Lanes.every (fun j => Nat.beq (letter w j) (slot 2 x ((rot+j)%(d+4)))) (d+7)

theorem local_eq (s : Folded) (d x ref rot price : ℕ) :
    localCheck s d x ref rot price = issued s d x ref rot price := by
  unfold localCheck issued
  cases h : s.words[ref/128]? <;> simp only [h,pin_eq]

def checkEntry (s : Folded) (d x record : ℕ) :=
  let z := Speed.field record 16 3
  let j := Speed.field record 8 8
  bif Nat.beq z 65535 then Nat.blt j (d+4) && Nat.beq (d + slot 2 x j) 0
  else bif Nat.beq z 65534 then Nat.blt j (d+4) &&
    Nat.beq (slot 2 x j + slot 2 x ((j+1)%(d+4))) 0
  else bif Nat.beq z 65533 then Nat.blt j 4 &&
    Nat.blt (Ledger15.multiplicity s.key j) (Redis.one j d + tally j x (d+4))
  else localCheck s d x z j (Speed.field record 48 0)
def fast (c : Index) (d k n : ℕ) :=
  Lanes.every (fun j => pin (k+j) fun x => pin (c.read d x) (checkEntry c.book d x)) n

theorem fast_eq (c : Index) (d k n : ℕ) : fast c d k n = c.group d k n := by
  unfold fast Index.group
  simp only [pin_eq,checkEntry,local_eq,inspect]
end
end T31.Slip

-- The local theorem audit includes private lemmas.
