module
public import T31.Trial16
public import T31.Parent16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Trial
open Speed Lanes Axes
noncomputable section

/- Each child either proves its own loss or borrows the parent bound.
The latter requires checking the parent segment in the same regime. -/
namespace Tape
variable (d : Tape)
def above (i : ℕ) :=
  let t := d.atId i
  !t.split || every (fun j => d.found t 8 j) 3

def use (mask : ℕ → ℕ) (i b : ℕ) :=
  (d.atId i).split && (mask i).testBit b
def charge (mask : ℕ → ℕ) (i : ℕ) :=
  let t := d.atId i
  let direct := lossCheck d.f t.a.N t.a.D d.W t.a.B
  (t.reject || direct 8) &&
    (!t.split || every (fun b => if d.use mask i b then borrow t.a.N t.a.B b else direct b) 8)

structure Paid (c : Axes.Source) (mask : ℕ → ℕ) : Prop where
  cert : c.certified = true
  rows : All (d.rail c) 0 d.dim
  read : All d.lookup 0 d.count
  parent : All d.above 0 d.count
  vtx : All d.geometry 0 d.count
  err : All (d.charge mask) 0 d.count
  wt : All d.labels 0 d.count
  pay : All d.costs 0 d.count

end Tape
end
end T31.Trial
