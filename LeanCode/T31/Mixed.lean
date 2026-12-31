module
public import T31.Plain
@[expose] public section
namespace T31.Labels.Mix
open Plain (Table offset)
def radix : Nat := 1099511627776
def lane (x y z u w : Nat) := x+radix*(y+radix*(z+radix*(u+radix*w)))
def code (p : Table) (i : Nat) :=
  let v := digit (i % 9)
  lane (v.a+1).toNat (v.b+1).toNat (v.c+1).toNat (v.d+1).toNat (p.W (i/9))

structure Acc where
  ok : Bool
  mass : Nat
  fee : Nat
  a : Nat
  b : Nat
  c : Nat

def fold (p : Table) : List Atom → Acc
  | [] => ⟨true,0,0,0,0,0⟩
  | z::l =>
    let r := fold p l
    ⟨decide (z.i < 72 ∧ z.j < 72 ∧ z.k < 72) && r.ok,r.mass+z.m,
      r.fee + z.m*p.price z.i z.j z.k,
      r.a + z.m*code p z.i, r.b + z.m*code p z.j, r.c + z.m*code p z.k⟩

def take (n m : Nat) : Mean :=
  let x := n/radix
  let y := x/radix
  let z := y/radix
  ⟨Int.ofNat (z/radix),⟨Int.ofNat (n%radix)-m,Int.ofNat (x%radix)-m,
      Int.ofNat (y%radix)-m,Int.ofNat (z%radix)-m⟩⟩

def unpack (u : Acc) : Total :=
  ⟨u.ok,u.mass,Int.ofNat u.fee-Int.ofNat (offset*u.mass),
    take u.a u.mass,take u.b u.mass,take u.c u.mass⟩

def run (p : Table) (g : Guide) : List Trio → Nat → Result
  | [], _ => ⟨true,0⟩
  | t::ts,l =>
    let a := fold p (head l)
    let r := run p g ts (tail l)
    ⟨a.ok && (a.mass == g.D) && r.ok, gain p.rates g t (unpack a) + r.val⟩
def check (p : Table) (g : Guide) (s l : Nat) :=
  let r := run p g (faces s) l
  r.ok && decide (0 < g.D ∧ 2*g.D < radix ∧ 62831853072 * Int.ofNat (wage g 31) <
    p.base * Int.ofNat g.D * 10000000000 + r.val)
def accept (p : Table) (w : Record) := check p (guide w.D w.w w.e) w.code w.l
end T31.Labels.Mix
