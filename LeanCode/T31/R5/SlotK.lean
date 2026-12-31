module

public import T31.R5.D

/-! Kernel part of the scalar inequalities of the stationary comparison (`Init` only): on a box, the difference of the
two sides is a quotient of polynomials in three nonnegative variables, and the numerator has no negative coefficient. -/

@[expose] public section
namespace T31.Ball.Cert
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open CAP

/-- Quantities of a box for which the kernel computes numerals. -/
structure Bx (α : Type) where
  Ns : α
  Nr : α
  D : α
  X : α
  H : α
  P : α
  Q : α

section
variable {α : Type} (A : Ar α)

def num (n : Nat) : α := A.int (Int.ofNat n)

/-- With `s = Ns / D`, `r = Nr / (D X)`, `p = P / H`, `q = Q / H`: the difference of the two sides for `L = 0`, times a
positive number. `g` is `1073741824 γ`, and the coefficients have the factor `2 ^ 34`. -/
def dif0 (g b : Nat) (B : Bx α) : α :=
  A.bind (A.mul B.Nr B.Nr) fun r2 => A.bind (A.mul B.Ns B.Ns) fun s2 =>
  A.bind (A.mul r2 B.Nr) fun r3 => A.bind (A.mul s2 B.Ns) fun s3 =>
  A.bind (A.mul (A.mul B.D B.D) B.D) fun d3 => A.bind (A.mul (A.mul B.X B.X) B.X) fun x3 =>
  A.bind (A.mul (A.mul r2 s3) (A.mul B.D B.X)) fun a => A.bind (A.mul (A.mul r3 s2) B.D) fun c =>
  A.bind (A.mul B.H B.H) fun h2 => A.bind (A.mul B.P B.P) fun p2 =>
  A.sub
    (A.mul (A.mul (num A 34359738368) (A.mul h2 B.H))
      (A.sub (A.add (A.mul (A.mul (num A (Nat.mul 8 (Nat.add 1073741824 (Nat.mul 2 g)))) B.H) (A.sub a c))
          (A.mul (num A (Nat.add 1073741824 g)) (A.add (A.mul B.Q c) (A.mul (num A 8) (A.mul B.P (A.mul r3 d3))))))
        (A.mul (num A g) (A.sub (A.mul B.Q a) (A.mul (num A 8) (A.mul (A.add B.P B.Q) (A.mul (A.mul d3 x3) s3)))))))
    (A.mul (A.mul (num A 17179869184) (A.mul r3 s3))
      (A.add (A.mul B.Q (A.add (A.mul h2 (A.add (A.add (A.mul (A.int (dec 44 41 b 0)) B.H) (A.mul (A.int (dec 44 41 b 2)) B.P))
            (A.mul (A.int (dec 44 41 b 4)) B.Q))) (A.mul (A.int (dec 44 41 b 5)) (A.mul p2 B.H))))
        (A.mul p2 (A.add (A.add (A.mul (A.int (dec 44 41 b 1)) h2) (A.mul (A.int (dec 44 41 b 3)) (A.mul B.P B.H)))
          (A.mul (A.int (dec 44 41 b 6)) p2)))))

/-- The factor of `L`, times the same positive number. -/
def dif1 (g b : Nat) (B : Bx α) : α :=
  A.bind (A.mul B.Nr B.Nr) fun r2 => A.bind (A.mul B.Ns B.Ns) fun s2 =>
  A.bind (A.mul r2 B.Nr) fun r3 => A.bind (A.mul s2 B.Ns) fun s3 =>
  A.bind (A.mul (A.mul r2 s3) (A.mul B.D B.X)) fun a => A.bind (A.mul (A.mul r3 s2) B.D) fun c =>
  A.bind (A.mul B.H B.H) fun h2 =>
  A.sub
    (A.mul (A.mul (num A 34359738368) (A.mul h2 B.H)) (A.sub (A.mul (num A (Nat.add 1073741824 g)) c) (A.mul (num A g) a)))
    (A.mul (A.mul (num A 8589934592) (A.mul r3 s3))
      (A.mul B.H (A.add (A.mul B.H (A.add (A.add (A.mul (A.int (dec 44 41 b 7)) B.H) (A.mul (A.int (dec 44 41 b 8)) B.P))
          (A.mul (A.int (dec 44 41 b 9)) B.Q))) (A.mul (A.int (dec 44 41 b 10)) (A.mul B.P B.P)))))

/-- The box uses 2^30 times the chord and displacement, and the same
scale for the fraction of the allowed excess q − (r−s)². V / 2^84 bounds q.
The continuation receives both endpoints for 2 L, scaled by H. -/
def boxB (V F S w0 w1 : Nat) (P0 P1 : Int) (x y v : α) (k : Bx α → α → α → α) : α :=
  A.bind (A.add (num A 1) v) fun ds => A.bind (A.add (num A 1) x) fun dx => A.bind (A.mul (num A 1073741824) (A.add (num A 1) y)) fun dy =>
  A.bind (A.add (num A S) (A.mul (num A (Nat.add S 2)) v)) fun ns => A.bind (A.add (A.int P0) (A.mul (A.int P1) x)) fun nr =>
  A.bind (A.add (num A w0) (A.mul (num A w1) y)) fun nw =>
  A.bind (A.mul dx dx) fun dx2 => A.bind (A.mul nr nr) fun ρ2 => A.bind (A.mul (num A V) dx2) fun vd =>
  A.bind (A.mul nw (A.sub vd (A.mul (num A (Nat.add 16777216 F)) ρ2))) fun nt => A.bind (A.add (A.mul (A.mul (num A 16777216) ρ2) dy) nt) fun nq =>
  A.bind (A.mul dx2 dy) fun xy =>
  A.bind (A.add (A.mul ns dx) (A.mul nr ds)) fun r =>
  A.bind (A.mul (num A 1073741824) ds) fun d =>
  A.bind (A.mul (num A 38685626227668133590597632) (A.mul ds xy)) fun h =>
  A.bind (A.sub (A.mul (num A 33554432) (A.mul (A.mul ns nr) (A.mul dx dy))) (A.mul ds nt)) fun p =>
  A.bind (A.mul (A.mul (num A 2) ds) nq) fun q =>
  A.bind (A.mul (A.mul (num A 2) ds) (A.sub (A.mul (num A V) xy) nq)) fun l =>
  k ⟨ns, r, d, dx, h, p, q⟩ (A.mul (A.mul (num A 2) ds) (A.mul (A.mul (num A F) ρ2) dy)) l

/-- The two numerators, one after the other: `D₀ + 2 L_min D₁` and `D₀ + 2 L_max D₁`. -/
def box0 (V F g b S w0 w1 : Nat) (P0 P1 : Int) (x y v : α) : α := boxB A V F S w0 w1 P0 P1 x y v fun B l _ => A.add (dif0 A g b B) (A.mul l (dif1 A g b B))
def box1 (V F g b S w0 w1 : Nat) (P0 P1 : Int) (x y v : α) : α :=
  boxB A V F S w0 w1 P0 P1 x y v fun B _ l => A.add (dif0 A g b B) (A.mul l (dif1 A g b B))
end

/-- `z` is a natural number, and all its `N` digits of width `w` are below `2 ^ (w - 1)`. -/
noncomputable def nonneg (w N : Nat) (z : Int) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun n => frcN n fun n => Nat.beq (Nat.land n (Nat.mul (Nat.sub (Nat.pow 2 w) (Nat.pow 2 (Nat.sub w 1))) (ones w N))) 0 &&
      Nat.beq (Nat.shiftRight n (Nat.mul w N)) 0)
    (fun _ => false) z

/-- A subdivision: in `ρ`, in the second variable, or none. -/
inductive Tr where
  | l : Tr
  | r (m : Int) (a b : Tr) : Tr
  | w (m : Nat) (a b : Tr) : Tr

/-- Every box of the subdivision is accepted. -/
noncomputable def cover (wd V F g b S : Nat) (t : Tr) : Nat → Nat → Int → Int → Bool :=
  Tr.rec (motive := fun _ => Nat → Nat → Int → Int → Bool)
    (fun w0 w1 P0 P1 =>
      Nat.ble w1 1073741825 && (decide (Int.natAbs P0 ≤ 1073741824) && decide (Int.natAbs P1 ≤ 1073741824)) && (Nat.ble w0 1073741825) &&
      nonneg wd 660 (box0 intAr V F g b S w0 w1 P0 P1 (pw wd) (pw (Nat.mul wd 12)) (pw (Nat.mul wd 60))) &&
      nonneg wd 660 (box1 intAr V F g b S w0 w1 P0 P1 (pw wd) (pw (Nat.mul wd 12)) (pw (Nat.mul wd 60))))
    (fun m _ _ ia ib w0 w1 P0 P1 => ia w0 w1 P0 m && ib w0 w1 m P1)
    (fun m _ _ ia ib w0 w1 P0 P1 => ia w0 m P0 P1 && ib m w1 P0 P1) t

end T31.Ball.Cert
