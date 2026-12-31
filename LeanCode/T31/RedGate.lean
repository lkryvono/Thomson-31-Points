module
public import T31.Batch16
@[expose] public section
noncomputable section
namespace G16.Red
open Speed Lanes
noncomputable def fastLookup (d : Trial.Tape) (i : Nat) :=
  let t := d.atId i
  if t.reject then skip t.a 8
  else if t.split then every (fun j => d.found t 0 j && d.found t 7 j) 3
  else every (fun j => d.found t 8 j) 3
noncomputable def terms (a b j : Nat) := at64 a (3*b+j)
noncomputable def direct (s : Fix.Slab) (a b : Nat) :=
  (s.G.ok && Speed.roots s.G.i s.d s.u && Nat.blt 0 s.d) &&
  (s.p.ok && s.q.ok && s.r.ok) &&
    Nat.ble (Fix.loss s.x.a s.p) (terms a b 0) &&
    Nat.ble (Fix.loss s.y.a s.q) (terms a b 1) &&
    Nat.ble (Fix.loss s.z.a s.r) (terms a b 2)
noncomputable def bound (t : Tile) (a b : Nat) :=
  every (fun j => Nat.blt (terms a b j) (2^50)) 3 &&
  Nat.blt (penalty t.B b) (2^59) &&
  Nat.ble (Fix.total (terms a b 0) (terms a b 1) (terms a b 2)) (penalty t.B b)
noncomputable def prorate (N a b j : Nat) :=
  let w := Nat.sub (at64 (pos N j 2) 0) (at64 (pos N j 0) 0)
  Nat.blt 0 w && shareLoss (at64 (pos N j (lowerIndex b j)) 0) (at64 (pos N j (upperIndex b j)) 0)
    (at64 (pos N j 0) 0) (at64 (pos N j 2) 0) (terms a b j) (terms a 8 j)
noncomputable def bill (d : Trial.Tape) (mask hint : Nat → Nat) (i : Nat) :=
  let t := d.atId i
  let a := hint i
  let dir := fun b => direct (slab d.f t.a.N t.a.D d.W t.a.B b) a b
  t.reject || (dir 8 && bound t.a a 8 && (!t.split || every (fun b =>
    bound t.a a b && (if d.use mask i b then every (prorate t.a.N a b) 3 else dir b)) 8))
-- Each 96-bit lane holds three four-bit anchors per octant.
-- 16 possible values, no validity check needed for the square inequality.
noncomputable def polynomial (a b c d : Nat) :=
  let p := Nat.add (Nat.add a (Nat.mul 4 b)) (Nat.add (Nat.mul 16 c) (Nat.mul 64 d))
  let p := Nat.add p (Nat.add (Nat.mul 4 (Nat.land a b)) (Nat.mul 8 (Nat.land a c)))
  let p := Nat.add p (Nat.add (Nat.mul 16 (Nat.land a d)) (Nat.mul 16 (Nat.land b c)))
  let p := Nat.add p (Nat.add (Nat.mul 32 (Nat.land b d)) (Nat.mul 64 (Nat.land c d)))
  p
structure Sides where
  l : Nat
  r : Nat
noncomputable def square (n Q k D : Nat) : Sides :=
  let q := F.col n Q k 4
  let bit := fun b => F.col n q b 1
  let a := bit 0
  let b := bit 1
  let c := bit 2
  let d := bit 3
  let p := polynomial a b c d
  let r := Nat.sub (Nat.add (Nat.mul 64 (F.ones n)) p) (Nat.mul 16 q)
  ⟨Nat.mul D p, Nat.mul D r⟩
noncomputable def pairAt (b j : Nat) (s : Sides) (fn : Nat → Nat → Nat) :=
  Nat.land (fn (lowerIndex b j) s.l) (fn (upperIndex b j) s.r)
noncomputable def verdict (f : Bool) (g : F.Shared) (a Q b : Nat) :=
  let k := if Nat.beq b 8 then 0 else Nat.mul b 12
  let cost := Nat.mul S (Nat.add g.vec (Nat.mul (F.ones g.n)
    (Nat.add (Nat.sub (Nat.mul 4 C) (bias f)) 1)))
  let sx := square g.n Q k (terms a b 0)
  let sy := square g.n Q (Nat.add k 4) (terms a b 1)
  let sz := square g.n Q (Nat.add k 8) (terms a b 2)
  pairAt b 2 sz fun z w => pairAt b 1 sy fun y v => pairAt b 0 sx fun x u =>
    F.ge g.n (F.vertexAll g (ix x y z)) (Nat.add cost (Nat.mul 78125000 (Nat.add u (Nat.add v w))))
noncomputable def covers (n T g m R I : Nat) :=
  let e := Scatter.packed n T 12 I R m
  !e.testBit 0 && Nat.beq (Nat.lor g e) (F.high n)
noncomputable def remit (d : Trial.Tape) (a Q i b : Nat) :=
  let t := d.atId i
  let k := t.to b
  let y := if (at64 a 27).testBit b then
    G16.Red.verdict d.f (shared d.f t.a.N d.W t.a.V t.a.B t.n t.T) a Q b
    else Lanes.verdict d.f d.W t.a b t.n t.T
  if Nat.beq k 0 then Nat.beq y (F.high t.n) else
    let c := d.atId (k-1)
    Nat.ble k i && Nat.beq c.coord t.coord && proper t.a c.a b &&
      covers t.n t.T y c.n c.T c.I
noncomputable def sends (d : Trial.Tape) (hint : Nat → Nat) (stream i : Nat) :=
  let a := hint i
  let t := d.atId i
  let Q := Speed.field (Nat.shiftRight stream (at64 a 28)) (Nat.mul t.n 96) 0
  t.onBoxes (remit d a Q i)
end G16.Red
