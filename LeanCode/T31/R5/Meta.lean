module
public import T31.R5.SlotK
@[expose] public section
namespace T31.Ball.Cert

/-- Rational chart data, with displacement in [-m,0) or [0,m) in units 2^-30. -/
structure Side where
  a : Nat
  F : Nat
  m : Nat
  tree : Tr

structure Row where
  S : Nat
  lo : Nat
  hi : Nat
  left : Side
  right : Side

structure Table where
  V : Nat
  g : Nat
  row : Nat → Row

noncomputable def sideOK (V g b S : Nat) (d : Side) (neg : Bool) : Bool :=
  decide (d.F ≤ 2^48) &&
  decide ((S+2)^2+d.a^2 < 8*2^60) &&
  decide (16*2^60*d.F ≤ 2^24*(S+d.a)^2+2*(S^2+d.a^2)*d.F) &&
  cover 896 V d.F g b S d.tree 0 1073741825 (if neg then -(d.m : Int) else 0)
    (if neg then 0 else d.m)

noncomputable def rowOK (T : Table) (D : Dat) (k : Nat) : Bool :=
  let r := T.row k
  let l := r.left
  let u := r.right
  let b := CAP.slot 484 D.b k
  decide (0 < r.S) && decide (r.S ≤ 2^31) &&
  (decide (l.a*10^11 ≤ r.lo*2^30) ||
    (decide (l.a ≤ r.S) && decide (T.V ≤ 2^24*(r.S-l.a)^2))) &&
  (decide ((r.S+2)*10^11 ≤ r.lo*2^30+l.m*10^11) ||
    decide (T.V ≤ (16777216+l.F)*l.m^2)) &&
  decide (u.a ≤ r.S) &&
  (decide (r.hi*2^30 < (r.S+u.m)*10^11) ||
    decide (T.V < (16777216+u.F)*u.m^2)) &&
  sideOK T.V T.g b r.S l true && sideOK T.V T.g b r.S u false
end T31.Ball.Cert
