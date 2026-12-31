module
public import T31.Pure16
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace G16
namespace Lanes
open Speed
namespace Scatter
noncomputable def front (w u x : Nat) := x % (1 <<< (w*u))
noncomputable def tail (w u x : Nat) := x >>> (w*u)
noncomputable def mark (n base size piece I R : Nat) : Nat → Nat
 | 0 => 0
 | k+1 =>
   let i := field I 16 k
   let x := Nat.sub i base
   let a := if Nat.blt i n && Nat.ble base i && Nat.blt x size &&
        Nat.beq (field piece 96 x) (field R 96 k)
     then Nat.shiftLeft 1 (Nat.add 95 (Nat.mul 96 x)) else 1
   Nat.lor a (mark n base size piece I R k)
noncomputable def part (n T I R m : Nat) :=
  let base := field I 16 0
  let size := Nat.sub (Nat.add 1 (field I 16 (Nat.sub m 1))) base
  let z := mark n base size (front 96 size (tail 96 base T)) I R m
  if z.testBit 0 then 1 else Nat.shiftLeft z (Nat.mul 96 base)
noncomputable def packed (n T : Nat) : Nat → Nat → Nat → Nat → Nat
 | 0,I,R,m => part n T I R m
 | d+1,I,R,m =>
   if Nat.ble m 96 then part n T I R m else
   let u := Nat.div m 2
   Nat.lor (packed n T d (tail 16 u I) (tail 96 u R) (Nat.sub m u))
     (packed n T d (front 16 u I) (front 96 u R) u)
end Scatter
structure CornerKey where
  x : Nat
  y : Nat
  z : Nat
  v : Nat
namespace CornerKey
noncomputable def read (N V i : Nat) := mk (pos N 0 (tier i)) (pos N 1 (mid i)) (pos N 2 (top i)) (pt V i)
noncomputable def ok (k : CornerKey) := roomWord k.v && Fix.checkV k.x k.y k.z k.v
noncomputable def same (k a : CornerKey) :=
  Nat.beq k.x a.x && Nat.beq k.y a.y && Nat.beq k.z a.z && Nat.beq k.v a.v
end CornerKey
structure PointCache where
  size : Nat
  point : Nat → CornerKey
namespace PointCache
variable (d : PointCache) (N V I : Nat)
noncomputable def uses := every (fun i => Nat.blt (at64 I i) d.size &&
  (CornerKey.read N V i).same (d.point (at64 I i))) 27
end PointCache
end Lanes
namespace Trial
open Lanes Speed
structure Points where
  cache : PointCache
  pointers : Nat → Nat
namespace Points
variable (p : Points) (d : Tape)
noncomputable def check (i : Nat) := (p.cache.point i).ok
noncomputable def refs (i : Nat) :=
  let t := d.atId i
  t.reject || p.cache.uses t.a.N t.a.V (p.pointers i)
end Points
namespace Tape
noncomputable def compare (n T g m R I : Nat) :=
  let e := Scatter.packed n T 12 I R m
  !e.testBit 0 && Nat.beq (Nat.xor (F.high n) g) e
variable (d : Tape)
noncomputable def remit (i b : Nat) :=
  let t := d.atId i
  let k := t.to b
  let y := verdict d.f d.W t.a b t.n t.T
  if Nat.beq k 0 then Nat.beq y (F.high t.n) else
    let a := d.atId (k-1)
    Nat.ble k i && Nat.beq a.coord t.coord && proper t.a a.a b &&
      compare t.n t.T y a.n a.T a.I
noncomputable def bills (i : Nat) := (d.atId i).onBoxes (d.remit i)
noncomputable def verifyFast (mask : Nat → Nat) (p : Points) :=
  every d.lookup d.count && every d.above d.count && every (d.charge mask) d.count &&
    every d.labels d.count && every d.bills d.count && every p.check p.cache.size &&
    every (p.refs d) d.count
end Tape
noncomputable def Fast (g : Grid) (W T : Nat) (f : Bool) (pool : Nat → Axes.Segment) (dim i j k : Nat) :=
  ∃ (count : Nat) (data : Nat → Unit) (mask : Nat → Nat) (p : Points) (id : Nat),
    let t := Tape.mk count data pool dim g W f
    t.verifyFast mask p = true ∧ t.target T id i j k = true
end Trial
end G16
end
