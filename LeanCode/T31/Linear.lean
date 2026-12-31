module
meta import T31Reader
public import T31.Trial

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
abbrev31 "Linear.bin"
namespace T31.Search.Packed
noncomputable section
def exposeBy (n f : Nat → Nat) (a b c wh other qa qb ta tb : Nat) :=
  let lt := cut qa ta &&& wh
  let rt := cut tb qb &&& wh
  let tri := f (n (lt ^^^ rt))
  let ad := f (n (c &&& lt))
  let bd := f (n (c &&& rt))
  let single := cut wh ((a &&& f ad) ||| (b &&& f bd)) ||| c
  other ||| (single &&& f tri)

def nzM (w m x : Nat) := (((x+Words.guard w-ones31 w) &&& Words.guard w) >>> 31)*m
def flipM (w m x : Nat) := ones31 w*m ^^^ x
theorem nzEq (w : Nat) : nzM w 4294967295 = nz w := by kernel_rfl
theorem flipEq (w : Nat) : flipM w 4294967295 = flip w := by kernel_rfl
theorem generalOpen (t : Tables31) (s : State31) (w b x l c : Nat) (p : Move31)
    (A B C wh other qa qb ta tb m : Nat) :
    linearopened t s (args w b x l c) p A B C wh other qa qb ta tb m =
    exposeBy (nzM w m) (flipM w m) A B C wh other qa qb ta tb := by kernel_rfl
end
end T31.Search.Packed
