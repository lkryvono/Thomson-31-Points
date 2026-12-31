module
public import T31.RedArc
public import T31.RedPage
@[expose] public section
noncomputable section
namespace G16.Red
open Speed Lanes
noncomputable def point (k : CornerKey) :=
  let a := Fix.corner k.x
  let b := Fix.corner k.y
  let c := Fix.corner k.z
  let g := Fix.gram a b c
  let d := at64 k.v 0
  let u := at64 k.v 1
  let f := Fix.fcode k.x k.y k.z
  roomWord k.v && (g.ok && Speed.roots g.i d u && Nat.blt 0 d) &&
  (f.ok && Nat.ble (at64 k.v 2) f.code) &&
  (ang a b c d u (at64 k.v 3) && ang b a c d u (at64 k.v 4) && ang c a b d u (at64 k.v 5))
end G16.Red
