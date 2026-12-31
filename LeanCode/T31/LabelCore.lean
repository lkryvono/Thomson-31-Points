module
public import Init

/-! P22/23. Integers only. The rotation record is the original 205-byte word,
least significant byte first. Each face has an eight-bit count followed by
that many 64-bit atoms (three seven-bit codes, then the mass). -/
@[expose] public section
namespace T31.Labels
structure Trio where
  i : Nat
  j : Nat
  k : Nat

def wedges (v y : Nat) : Nat → Nat → Nat → List Trio
  | 0, _, _ => []
  | n+1, x, l =>
    let z := if n = 0 then y else l%256-97
    let tail := wedges v y n z (l >>> 8)
    if v < x ∧ v < z then ⟨v,x,z⟩ :: tail else tail

def spins : Nat → Nat → Nat → List Trio
  | 0, _, _ => []
  | n+1, v, s =>
    let d := s % 256 - 65
    let x := (s >>> 8) % 256 - 97
    wedges v x d x (s >>> 16) ++ spins n (v+1) (s >>> (8*(d+1)))
def faces (s : Nat) := spins 31 0 s

structure Vec where
  a : Int
  b : Int
  c : Int
  d : Int

def neg (p : Vec) : Vec := ⟨-p.a,-p.b,-p.c,-p.d⟩
def inc (p : Vec) (m : Int) (q : Vec) : Vec :=
  ⟨p.a+m*q.a,p.b+m*q.b,p.c+m*q.c,p.d+m*q.d⟩
def blank : Vec := ⟨0,0,0,0⟩
def digit : Nat → Vec
  | 0 => ⟨0,0,0,-1⟩
  | 1 => ⟨0,0,-1,0⟩
  | 2 => ⟨0,-1,0,0⟩
  | 3 => ⟨-1,0,0,0⟩
  | 5 => ⟨1,0,0,0⟩
  | 6 => ⟨0,1,0,0⟩
  | 7 => ⟨0,0,1,0⟩
  | 8 => ⟨0,0,0,1⟩
  | _ => blank
def debit (b p q : Vec) : Int :=
  (p.a-q.a).natAbs*b.a + (p.b-q.b).natAbs*b.b + (p.c-q.c).natAbs*b.c + (p.d-q.d).natAbs*b.d

structure Rates where
  base : Int
  W : Nat → Int
  B : Vec
  price : Nat → Nat → Nat → Int

structure Mean where
  w : Int
  e : Vec
def start : Mean := ⟨0,blank⟩
def count (P : Rates) (p : Mean) (z m : Nat) : Mean :=
  ⟨p.w + m*P.W (z/9),inc p.e m (digit (z%9))⟩

structure Atom where
  i : Nat
  j : Nat
  k : Nat
  m : Nat

def atoms : Nat → Nat → List Atom
  | 0, _ => []
  | n+1, z =>
     ⟨z%128,(z >>> 7)%128,(z >>> 14)%128,(z >>> 21)%8796093022208⟩ :: atoms n (z >>> 64)
def head (l : Nat) := atoms (l % 256) (l >>> 8)
def tail (l : Nat) := l >>> (8+64*(l%256))

structure Total where
  ok : Bool
  mass : Nat
  bill : Int
  a : Mean
  b : Mean
  c : Mean
def sum (P : Rates) : List Atom → Total
  | [] => ⟨true,0,0,start,start,start⟩
  | z::l =>
    let r := sum P l
    ⟨decide (z.i < 72 ∧ z.j < 72 ∧ z.k < 72) && r.ok,
      r.mass+z.m, r.bill + z.m*P.price z.i z.j z.k,
      count P r.a z.i z.m, count P r.b z.j z.m, count P r.c z.k z.m⟩

/-- Dual variables only. Correctness requires no assumptions on how these
integers were obtained. A compact encoding is given at the end. -/
structure Guide where
  D : Nat
  a : Nat → Nat
  edge : Nat → Nat → Vec
def Guide.arrow (g : Guide) (x y : Nat) :=
  if x < y then g.edge x y else if y < x then neg (g.edge y x) else blank

def penalty (P : Rates) (g : Guide) (x y z : Nat) (m : Mean) : Int :=
  3*(m.w-g.a x).natAbs + debit P.B m.e (g.arrow y z)
def gain (P : Rates) (g : Guide) (t : Trio) (u : Total) : Int :=
  10000000000 * (u.bill - penalty P g t.i t.j t.k u.a -
    penalty P g t.j t.k t.i u.b - penalty P g t.k t.i t.j u.c) +
  11200000000 * Int.ofNat (g.a t.i + g.a t.j + g.a t.k)

structure Result where
  ok : Bool
  val : Int
def run (P : Rates) (g : Guide) : List Trio → Nat → Result
  | [], _ => ⟨true,0⟩
  | t::ts, l =>
    let u := sum P (head l)
    let r := run P g ts (tail l)
    ⟨u.ok && (u.mass == g.D) && r.ok, gain P g t u + r.val⟩

def wage (g : Guide) : Nat → Nat
  | 0 => 0
  | n+1 => wage g n + g.a n
def check (P : Rates) (g : Guide) (s l : Nat) : Bool :=
  let r := run P g (faces s) l
  r.ok && decide (0 < g.D ∧ 62831853072 * Int.ofNat (wage g 31) <
    P.base * Int.ofNat g.D * 10000000000 + r.val)

def rank (i j k : Nat) : Nat :=
  let x := min (min i j) k
  let z := max (max i j) k
  let y := i+j+k-x-z
  z*(z+1)*(z+2)/6 + y*(y+1)/2 + x

def packed (block : Nat → Nat) (i j k : Nat) : Int :=
  let n := rank i j k
  Int.ofNat ((block (n/1024) >>> (44*(n%1024)))%17592186044416)-8796093022208

def coord (n : Nat) : Int := Int.ofNat (n%1099511627776) - 549755813888
def guide (m w u : Nat) : Guide where
  D := m
  a i := (w >>> (80*i))%1208925819614629174706176
  edge i j :=
    let p := u >>> (160*(j*(j-1)/2+i))
    ⟨coord p, coord (p >>> 40), coord (p >>> 80),coord (p >>> 120)⟩
structure Record where
  code : Nat
  D : Nat
  w : Nat
  e : Nat
  l : Nat
def accept (P : Rates) (r : Record) := check P (guide r.D r.w r.e) r.code r.l
end T31.Labels
