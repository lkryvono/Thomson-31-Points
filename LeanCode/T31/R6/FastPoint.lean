module
public import T31.R6.Point
public import T31.Vtx16

@[expose] public section

namespace T31.Rims
open Wide CAP Face Speed Fix
set_option maxHeartbeats 1300000

structure Fans where
  x : List Vec.Aff
  y : List Vec.Aff
  z : List Vec.Aff

structure Key where
  i : ℕ
  R : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

namespace Fast
def makeV (n l m d u : ℕ) :=
  pack64 d (pack64 u (pack64 (fcode n l m).code
    (Speed.angles (Fix.corner n).raw (Fix.corner l).raw (Fix.corner m).raw d u)))

def check (w : Fans) (fee : ℤ) (x y z : Key) (d u L : ℕ) :=
  let v := makeV x.i y.i z.i d u
  let a := at64 v 3
  let b := at64 v 4
  let c := at64 v 5
  let t := 6*(Vec.A:ℤ)+Rims.S*((at64 v 2:ℤ)-Speed.C+fee-L)
  checkV x.i y.i z.i v &&
    ((((Nat.ble a Vec.angleBound && Nat.ble b Vec.angleBound) && Nat.ble c Vec.angleBound) &&
       decide (0 ≤ t)) &&
    Vec.ok (Vec.corner w.x a x.a) (Vec.corner w.y b y.b) (Vec.corner w.z c z.c) t.toNat)

def fans (p : Rates) : Fans := ⟨Fan.rates p.book 0,Fan.rates p.book 1,Fan.rates p.book 2⟩
def key (p : Rates) (i R : ℕ) : Key := ⟨i,R,p.line R 0,p.line R 1,p.line R 2⟩
def paid (R : ℕ) (s : Spec) := (s.transfer R + Speed.C).toNat
theorem paid_eq (R : ℕ) (s : Spec) : Fix.amt (paid R s) = (s.transfer R:ℝ) := by
  have sm : 0 ≤ s.transfer R + (Speed.C:ℤ) := by
    unfold Spec.transfer Rates.pay
    norm_num [unitBall,Speed.C];omega
  have t := Int.toNat_of_nonneg sm
  unfold Fix.amt paid
  rw [← Int.cast_natCast (R:=ℝ),t,Int.cast_add,Int.cast_natCast,add_sub_cancel_right]

noncomputable section
variable {p : Rates} {s : Spec} {w : Fans} {x y z : Key} {d u L : ℕ} {a b c : Branch}
def atX (i : Key) := v (at64 i.i 0)
structure Fits (p : Rates) (x : Key) (s : Spec) (i : Branch) : Prop where
  cache : x = key p x.i x.R
  node : Node x.i i (atX x)
  valid : (Jet.dot.v (atX x))^2 < 1
  transfer : (s.transfer x.R:ℝ) ≤ P16.S * i.tr.v (atX x)

attribute [local irreducible] Rates.line Vec.corner Fan.rates Vec.ok checkV
set_option maxRecDepth 8192
theorem verified (h : Fan.Labels p.book) (sg : s.Valid p) (e : w = fans p)
    (pa : Fits p x s a) (pb : Fits p y s.next b) (pc : Fits p z s.next.next c)
    (ok : check w p.book.fee x y z d u L = true) :
    ∃ q : P16.Vertex, q.Correct a b c (atX x) (atX y) (atX z) ∧
      q.Pays (p.book.W s.l) (p.book.W s.m) (p.book.W s.n) (s.fee p) L := by
  let v := makeV x.i y.i z.i d u
  have o : checkV x.i y.i z.i v = true ∧ p.pixels ((at64 v 2:ℤ)-Speed.C) L
      (at64 v 3) (at64 v 4) (at64 v 5) x.R y.R z.R = true := by
    rw [e,pa.cache,pb.cache,pc.cache] at ok
    simp only [check,fans,key,Rates.pixels,Rates.target,Rates.panel,v,Bool.and_eq_true] at ok ⊢
    exact ok
  have z0 := vx_sound (V:=v) (X:=paid x.R s) (Y:=paid y.R s.next) (Z:=paid z.R s.next.next)
    pa.node pb.node pc.node pa.valid pb.valid pc.valid (by rw [paid_eq];exact pa.transfer)
    (by rw [paid_eq];exact pb.transfer) (by rw [paid_eq];exact pc.transfer) o.1
  refine ⟨_,z0,?_⟩
  have ar := Rates.pixels_ok h sg o.2
  simp only [P16.Vertex.Pays,vertex,paid_eq]
  rw [show P16.S=(Rims.S:ℝ) by norm_num [P16.S,Rims.S]]
  unfold Fix.amt
  exact_mod_cast ar

end
end Fast
end T31.Rims
