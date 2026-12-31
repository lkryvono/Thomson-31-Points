module
meta import T31Reader
public import T31.Insert
public import T31.Stage

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed
namespace Sim

def otherPart (d : Sim) (left : Nat) := cut d.wh left ||| d.c
def leading (d : Sim) (left : Nat) := mux d.split left d.single &&& flipM d.w d.m d.tri
def preH (d : Sim) := d.h + Words.guard d.w - ones31 d.w
def shift (d : Sim) (k : Nat) :=
  if k<3 then mux (spM d.w d.m d.preH k) (holes d.s k) (holes d.s (k+1))
  else ((holes d.s k ^^^ 0) &&& spM d.w d.m d.preH k) ^^^ 0
def here (d : Sim) (k : Nat) := nzM d.w d.m (d.shift k)
def stop (d : Sim) (k : Nat) :=
  cut (if k=0 then (ones31 d.w*d.m) else d.here (k-1)) (d.here k)
def second (d : Sim) (left k : Nat) := d.stop k &&& d.split &&& d.otherPart left
def insert (d : Sim) (left k : Nat) :=
  d.shift k ||| (d.leading left &&& d.stop k) ||| (if k=0 then 0 else d.second left (k-1))

def checkSplit (d : Sim) (left : Nat) :=
  let right := d.otherPart left
  let invalid := (d.wh ^^^ (left ||| right)) ||| ((left &&& right) ^^^ d.c) |||
    cut d.a left ||| cut d.b right ||| flipM d.w d.m (threeM d.w d.m left) ||| flipM d.w d.m (threeM d.w d.m right)
  let crossing := agg 31 fun k =>
    spM d.w d.m (cut left d.c) k &&& (d.put k ^^^ d.putT k) &&& cut right d.c
  d.split &&& invalid ||| (d.split &&& crossing) ||| d.second left 3

def checkEdge (d : Sim) :=
  (ones31 d.w*d.m) &&& (manyM d.w d.m d.a ||| manyM d.w d.m d.b ||| manyM d.w d.m d.h |||
    flipM d.w d.m (nzM d.w d.m d.a) ||| flipM d.w d.m (nzM d.w d.m d.b) ||| flipM d.w d.m (nzM d.w d.m d.h) |||
    cut (d.a ||| d.b) d.wh ||| cut d.b (cut (d.back d.a) (d.out d.a)) |||
    manyM d.w d.m d.lt ||| manyM d.w d.m d.rt ||| flipM d.w d.m (nzM d.w d.m d.lt) ||| flipM d.w d.m (nzM d.w d.m d.rt))
end Sim

theorem sameInsert (d : Edit) (l k : Nat) :
    (Sim.mk d 4294967295).insert l k = d.insert l k := by kernel_rfl
theorem sameSplit (d : Edit) (l : Nat) :
    (Sim.mk d 4294967295).checkSplit l = d.checkSplit l := by kernel_rfl
theorem sameCheck (d : Edit) :
    (Sim.mk d 4294967295).checkEdge = d.checkEdge := by kernel_rfl
theorem sameLive (d : Edit) (t : Tables31) :
    (Sim.mk d 4294967295).live t = d.live t := by kernel_rfl
end T31.Search.Packed
