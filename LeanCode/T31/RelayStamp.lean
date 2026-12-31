module
meta import T31Reader
public import T31.RelayOne

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Relay
noncomputable section

-- One reader comparison per child instead of 40 reductions of the parent.
def fieldAt (s : State31) (j : Nat) :=
  if j<31 then rows s j else if j<35 then holes s (j-31) else
  if j=35 then s.l4 else if j=36 then s.l5 else if j=37 then s.l6 else
  if j=38 then s.l7 else s.cap6

def collect (g : Nat → Nat) (n : Nat) :=
  Nat.rec (motive:=fun _ => Nat) 0 (fun j x =>
    x ||| ((g j &&& 4294967295) <<< (32*j))) n

def stamp (s : State31) (k : Nat) :=
  collect (fun j => fieldAt s j >>> (32*k)) 40

theorem collectHigh (g : Nat → Nat) (n i : Nat) (le : 32*n≤i) :
    (collect g n).testBit i = false := by
  induction n with
  | zero => exact Nat.zero_testBit _
  | succ n ih =>
    change (collect g n ||| ((g n &&& (2^32-1)) <<< (32*n))).testBit i=false
    rw [Nat.testBit_or,ih (by omega),Bool.false_or,Nat.testBit_shiftLeft,
      Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_false (show ¬i-32*n<32 by omega),
      Bool.and_false,Bool.and_false]

theorem collectRead (g : Nat → Nat) (n i j : Nat) (hi : i<n) (hj : j<32) :
    (collect g n).testBit (32*i+j)=(g i).testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (collect g n ||| ((g n &&& (2^32-1)) <<< (32*n))).testBit _=_
    rw [Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases h : i=n
    · subst i
      rw [collectHigh _ _ _ (by omega),Bool.false_or,decide_eq_true (by omega),
        Bool.true_and,Nat.add_sub_cancel_left,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
        decide_eq_true hj,Bool.and_true]
    · rw [decide_eq_false (by omega),Bool.false_and,Bool.or_false,ih (by omega)]

theorem fieldEq (s : State31) (c : Col) (h : c≠.lane) : fieldAt s (idx c)=col s c := by
  cases c <;> first | rfl | contradiction

theorem stampRow (s : State31) (k : Nat) : payload s k=rawRow (stamp s k) := by
  funext c j
  by_cases h : c=.lane
  · subst c;rfl
  have high : idx c<40 := by cases c <;> first | contradiction | decide
  have e := collectRead (fun i => fieldAt s i >>> (32*k)) 40 (idx c) j.val high j.isLt
  rw [fieldEq _ _ h,Nat.testBit_shiftRight] at e
  cases c <;> first | contradiction | exact e.symm

theorem link {s : State31} {k x : Nat} (ok : stamp s k=x) : payload s k=rawRow x :=
  (stampRow s k).trans (congrArg rawRow ok)

end
end T31.Search.Packed.Relay
