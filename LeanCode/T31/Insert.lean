module
meta import T31Reader
public import T31.After

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed
namespace Edit

def otherPart (d : Edit) (left : Nat) := cut d.wh left ||| d.c
def leading (d : Edit) (left : Nat) := mux d.split left d.single &&& flip d.w d.tri
def preH (d : Edit) := d.h + Words.guard d.w - ones31 d.w
def shift (d : Edit) (k : Nat) :=
  if k<3 then mux (sp d.w d.preH k) (holes d.s k) (holes d.s (k+1))
  else ((holes d.s k ^^^ 0) &&& sp d.w d.preH k) ^^^ 0
def here (d : Edit) (k : Nat) := nz d.w (d.shift k)
def stop (d : Edit) (k : Nat) :=
  cut (if k=0 then Words.rep d.w else d.here (k-1)) (d.here k)
def second (d : Edit) (left k : Nat) := d.stop k &&& d.split &&& d.otherPart left
def insert (d : Edit) (left k : Nat) :=
  d.shift k ||| (d.leading left &&& d.stop k) ||| (if k=0 then 0 else d.second left (k-1))

def checkSplit (d : Edit) (left : Nat) :=
  let right := d.otherPart left
  let invalid := (d.wh ^^^ (left ||| right)) ||| ((left &&& right) ^^^ d.c) |||
    cut d.a left ||| cut d.b right ||| flip d.w (three d.w left) ||| flip d.w (three d.w right)
  let crossing := agg 31 fun k =>
    sp d.w (cut left d.c) k &&& (d.put k ^^^ d.putT k) &&& cut right d.c
  d.split &&& invalid ||| (d.split &&& crossing) ||| d.second left 3

def checkEdge (d : Edit) :=
  Words.rep d.w &&& (many d.w d.a ||| many d.w d.b ||| many d.w d.h |||
    flip d.w (nz d.w d.a) ||| flip d.w (nz d.w d.b) ||| flip d.w (nz d.w d.h) |||
    cut (d.a ||| d.b) d.wh ||| cut d.b (cut (d.back d.a) (d.out d.a)) |||
    many d.w d.lt ||| many d.w d.rt ||| flip d.w (nz d.w d.lt) ||| flip d.w (nz d.w d.rt))
end Edit
theorem shiftEq (d : Edit) (k : Nat) : d.shift k =
    mux (sp d.w d.preH k) (holes d.s k) (if k<3 then holes d.s (k+1) else 0) := by
  unfold Edit.shift
  split
  · rfl
  · rw [mux,Nat.xor_comm 0]
end T31.Search.Packed
