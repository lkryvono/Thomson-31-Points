module
public import T31.QPages
@[expose] public section
noncomputable section
namespace T31.Exit6.Red
open Labels
def bit (a b : Nat) := Nat.shiftLeft 1 (Nat.add (Nat.mul 32 a) b)
def front (a b c : Nat) := Nat.lor (bit a b) (Nat.lor (bit b c) (bit c a))
def packed (m : Nat) : List Trio → Nat → Nat → Bool
  | [],u,v => Nat.beq u m && Nat.beq v m
  | t::ts,u,v =>
    forceBool t.i fun i => forceBool t.j fun j => forceBool t.k fun k =>
    Nat.blt i 31 && Nat.blt j 31 && Nat.blt k 31 && !(Nat.beq i j) &&
    forceBool (front i j k) fun a =>
    Nat.beq (Nat.land u a) 0 &&
    forceBool (Nat.lor u a) fun y =>
    forceBool (Nat.lor v (front j i k)) fun z => packed m ts y z
def record (s m : Nat) :=
  let v := faces s
  Nat.beq v.length 58 && once (fun x => x%4153) (v.map mark) 0 && packed m v 0 0
def stripe : Nat := ((1 <<< (32*31))-1)/4294967295
def cols (m p : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight m i) stripe) (get p i)) (cols m p i)
def bits32 (a i : Nat) := Nat.land (Nat.shiftRight a (Nat.mul 32 i)) 4294967295
def rows (j : Job) (k p v : Nat) : Nat → Bool
 | 0 => true
 | i+1 =>
   let w := 32*j.cuts
   let row := Nat.land (Nat.shiftRight j.code (w*get p i)) (Nat.sub (Nat.shiftLeft 1 w) 1)
   let a := bits32 v i
   Nat.beq (Nat.land a (Nat.shiftRight row (32*k))) a && rows j k p v i
def accepts (j : Job) (k : Nat) (h : Hit) (m : Nat) :=
  names h && forceBool (cols m h.forth 31) fun v => rows j k h.forth v 31
abbrev Keys := List (Nat × Nat × Hit × Nat)
def one (x : Nat → List (Nat × Nat)) (j : Job) (v : Nat × Nat × Hit × Nat) :=
  match (x (v.2.1 / 100))[v.2.1 % 100]? with
  | none => false
  | some (s,m) => Nat.beq v.2.2.1.code s && Nat.beq v.2.2.2 m && accepts j v.1 v.2.2.1 m
def part (x : Nat → List (Nat × Nat)) (j : Job) (l : Keys) := l.all (one x j)
end T31.Exit6.Red
