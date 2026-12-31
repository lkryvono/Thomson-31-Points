module
public import T31.LabelCore
@[expose] public section
noncomputable section
namespace T31.Exit6
open Labels
def arrows (t : Trio) := [(t.j,t.k),(t.k,t.i),(t.i,t.j)]
def darts (s : Nat) := (faces s).flatMap arrows
structure Hit where
  code : Nat
  forth : Nat
  back : Nat

def get (p x : Nat) := (p >>> (8*x)) % 256
def names (h : Hit) :=
  (List.range 31).all fun i => Nat.blt (get h.forth i) 31 &&
    Nat.beq (get h.back (get h.forth i)) i

def addr (h : Hit) (w : Nat → Nat → Bool) (x y : Nat) :=
  w (get h.forth x) (get h.forth y)
def face (h : Hit) (w : Nat → Nat → Bool) (t : Trio) :=
  Nat.blt t.i 31 && Nat.blt t.j 31 && Nat.blt t.k 31 &&
    addr h w t.i t.j && addr h w t.j t.k && addr h w t.k t.i
def mark (t : Trio) := 2^t.i + 2^t.j + 2^t.k
abbrev Arrow := Nat × Nat
def forceBool (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive:=fun _ => Bool) (f 0) (fun k _ => f (Nat.succ k)) n
def once {α : Type} (f : α → Nat) : List α → Nat → Bool
  | [],_ => true
  | x::xs,s => forceBool (f x) fun q => forceBool s fun t => !(t.testBit q) && once f xs (t ||| 2^q)
def bits {α : Type} (f : α → Nat) : List α → Nat
 | [] => 0
 | a::l => 2^(f a) ||| bits f l

def dir (a : Arrow) := 32*a.1+a.2
def balanced (d : List Arrow) :=
  once dir d 0 && (d.all fun a => Nat.blt a.1 32 && Nat.blt a.2 32) &&
    Nat.beq (bits dir d) (bits (fun a => dir a.swap) d)

def shape (s : Nat) :=
  let v := faces s
  Nat.beq v.length 58 && once (fun x => x%4153) (v.map mark) 0 && balanced (darts s)
def light (w : Nat → Nat → Bool) (h : Hit) :=
  names h && (faces h.code).all (face h w)
structure Job where
  cuts : Nat
  code : Nat
  exits : List Nat

def Job.bit (j : Job) (k x y : Nat) :=
  let w := 32*j.cuts
  let row := Nat.land (Nat.shiftRight j.code (w*x)) (Nat.sub (Nat.shiftLeft 1 w) 1)
  row.testBit (32*k+y)
def Job.quick (j : Job) (p : Nat × Hit) := light (j.bit p.1) p.2
/-- A table consists only of checked terminal rotations. -/
def Roster (codes : List Nat) := codes.all shape = true
def Job.Bound (j : Job) (codes : List Nat) :=
  ∃ l : List (Nat × Hit), l.map Prod.fst = j.exits ∧ l.all j.quick = true ∧
    l.all (fun p => codes.contains p.2.code) = true
theorem Job.exact {j : Job} {codes : List Nat} (h : j.Bound codes) (s : Roster codes)
    {k : Nat} (e : k ∈ j.exits) :
    ∃ t : Hit, t.code ∈ codes ∧ shape t.code = true ∧ light (j.bit k) t = true := by
  obtain ⟨l,r,a,b⟩ := h
  rw [← r] at e
  obtain ⟨⟨u,t⟩,v,rfl⟩ := List.mem_map.mp e
  have n := List.contains_iff_mem.mp (List.all_eq_true.mp b _ v)
  exact ⟨t,n,List.all_eq_true.mp s _ n,List.all_eq_true.mp a _ v⟩
end T31.Exit6
end
