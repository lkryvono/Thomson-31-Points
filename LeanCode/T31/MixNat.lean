module
public import T31.Mixed
@[expose] public section
namespace T31.Labels.Mix
open Plain (Table offset)
def delta (a b : Nat) := (a-b)+(b-a)
/-- A seven-bit dictionary index per unordered pair, followed by at most
87 distinct transfer vectors. The guide need not be optimal or consistent. -/
def lookup (e i j : Nat) := e >>> (3255 + 160*((e >>> (7*(j*(j-1)/2+i)))%128))
def dense (w : Record) : Guide where
  D := w.D
  a i := (w.w >>> (80*i))%1208925819614629174706176
  edge i j :=
    let p := lookup w.e i j
    ⟨coord p, coord (p >>> 40), coord (p >>> 80),coord (p >>> 120)⟩
def pivot : Nat := 549755813888
def drift (m x y : Nat) (r : Bool) :=
  if r then delta (x+y) (m+pivot) else delta (x+pivot) (m+y)
def error (B : Vec) (z m v : Nat) (r : Bool) :=
  drift m (z%radix) (v%radix) r * B.a.toNat +
  drift m (z/radix%radix) ((v >>> 40)%radix) r * B.b.toNat +
  drift m (z/radix/radix%radix) ((v >>> 80)%radix) r * B.c.toNat +
  drift m (z/radix/radix/radix%radix) ((v >>> 120)%radix) r * B.d.toNat
def dev (B : Vec) (w : Record) (z i j k : Nat) :=
  3 * delta (z/radix/radix/radix/radix) ((w.w >>> (80*i))%1208925819614629174706176) +
   if j < k then error B z w.D (lookup w.e j k) false
   else if k < j then error B z w.D (lookup w.e k j) true
   else error B z w.D (lane pivot pivot pivot pivot 0) false
def gross (p : Table) (w : Record) (t : Trio) (u : Acc) :=
  let g := dense w
  10000000000 * u.fee + 11200000000 * (g.a t.i + g.a t.j + g.a t.k)
def loss (p : Table) (w : Record) (t : Trio) (u : Acc) :=
  10000000000 * (offset*w.D + dev p.B w u.a t.i t.j t.k +
    dev p.B w u.b t.j t.k t.i + dev p.B w u.c t.k t.i t.j)

structure Cost where
  ok : Bool
  pay : Nat
  due : Nat
def scan (p : Table) (w : Record) : List Trio → Nat → Cost
  | [],_ => ⟨true,0,0⟩
  | t::ts,l =>
    let a := fold p (head l)
    let r := scan p w ts (tail l)
    ⟨a.ok && (a.mass == w.D) && r.ok,gross p w t a + r.pay,loss p w t a + r.due⟩
def balance (u : Cost) := Int.ofNat u.pay - Int.ofNat u.due
def priced (p : Table) (w : Record) :=
  let r := scan p w (faces w.code) w.l
  r.ok && decide (0 < w.D ∧ 2*w.D < radix ∧ 62831853072 * Int.ofNat (wage (dense w) 31) <
    p.base * Int.ofNat w.D * 10000000000 + balance r)
end T31.Labels.Mix
