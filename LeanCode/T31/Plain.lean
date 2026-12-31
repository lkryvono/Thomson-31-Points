module
public import T31.LabelCore

/-! P22 special case. Three bits/vertex and four bits/unordered pair.
All opposite labels are complementary by construction. The price lookup
and the entire fold over the map use naturals, followed by one signed test. -/
@[expose] public section
namespace T31.Labels.Plain

structure Table where
  base : Int
  W : Nat → Nat
  B : Vec
  price : Nat → Nat → Nat → Nat

def offset : Nat := 8796093022208
def Table.rates (p : Table) : Rates :=
  ⟨p.base,fun i => Int.ofNat (p.W i),p.B,fun i j k => Int.ofNat (p.price i j k)-Int.ofNat offset⟩

structure Cert where
  code : Nat
  w : Nat
  e : Nat

def tag (c : Cert) (i : Nat) := (c.w >>> (3*i))%8
def pick (c : Cert) (i j : Nat) := ((c.e >>> (4*(j*(j-1)/2+i)))%16)%9
def useEdge (c : Cert) (i j : Nat) :=
  if i < j then pick c i j else if j < i then 8-pick c j i else 4

def guide (p : Table) (c : Cert) : Guide :=
  ⟨1,fun i => p.W (tag c i),fun i j => digit (pick c i j)⟩

def z (c : Cert) (i j k : Nat) := 9*tag c i + useEdge c j k

def charge (p : Table) (c : Cert) (t : Trio) :=
  let x := tag c t.i
  let y := tag c t.j
  let w := tag c t.k
  10000000000 * p.price (9*x + useEdge c t.j t.k) (9*y + useEdge c t.k t.i) (9*w + useEdge c t.i t.j) +
    11200000000 * (p.W x + p.W y + p.W w)
def total (p : Table) (c : Cert) : List Trio → Nat
  | [] => 0
  | f::l => charge p c f + total p c l

def net (p : Table) (c : Cert) (l : List Trio) :=
  Int.ofNat (total p c l) - Int.ofNat (l.length * (offset * 10000000000))

def accept (p : Table) (c : Cert) :=
  decide (62831853072 * Int.ofNat (wage (guide p c) 31) <
    p.base*10000000000 + net p c (faces c.code))
def read (block : Nat → Nat) (i j k : Nat) :=
  let n := rank i j k
  (block (n/1024) >>> (44*(n%1024)))%17592186044416
end T31.Labels.Plain
