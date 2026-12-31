module
public import T31.R6.Knots
public import T31.R6.FastPoint

@[expose] public section

namespace T31.Rims
open Wide CAP Face Outer
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
structure Plan where
  p : Rates
  t : Table
  L : Radius
  g : ℕ → ℕ → Bool → RP
  w : Fans
  mid : ℕ
  dev : ℕ
namespace Plan
variable (D : Plan)
def poly (a x z : ℕ) :=
  if Nat.blt a x then D.g a x (Nat.beq z 2)
  else if Nat.blt x a then (D.g x a (Nat.beq z 2)).neg else RP.con 0

def knot (z : ℕ) (u : Key) :=
  all5 fun a => all5 fun x => node ((Speed.at64 u.i 0:ℤ)-Speed.C)
    ((D.poly a x z).below (Rates.pay u.R a x))
def bend (z : ℕ) (a b k : ℤ) :=
  all5 fun i => all5 fun x => strip a b ((D.poly i x z).d.d.above k) 512
noncomputable section
def tr (a x z : ℕ) := Jet.scale (1/P16.S) (D.poly a x z).jet
def value (a x : ℕ) (r : ℝ) :=
  (D.poly a x (if r ≤ Face.C then 0 else 2)).atR r
def exchange : Rims.Tr := fun i j k w r => (D.p.shift i j k w:ℝ)/2 - D.value k w r
def weight (s : Spec) : ℝ := D.p.book.W s.l
def axis (s : Spec) (z : ℕ) : Branch :=
  (D.t.c D.L).branch z (D.tr s.a s.x z) (D.weight s / P16.S)
def raw (s : Spec) (r u v : ℝ) := D.value s.a s.x r + D.weight s * Labels.ang r u v
def score (s : Spec) (r u v : ℝ) :=
  P16.S*(D.t.c D.L).price.F r u v + D.raw s r u v + D.raw s.next u v r + D.raw s.next.next v r u
def goal (r u v : ℝ) := ∀ s, s.Valid D.p → (s.fee D.p:ℝ) ≤ D.score s r u v

theorem reverse (i j k w : ℕ) (r : ℝ) :
    D.exchange i j k w r = -D.exchange j i w k r := by
  have t : D.value k w r = -D.value w k r := by
    unfold value poly
    rcases lt_trichotomy k w with h|h|h
    · simp [Nat.blt_eq,h,h.not_gt]
    · subst k;simp [Nat.blt_eq]
    · simp [Nat.blt_eq,h,h.not_gt]
  unfold exchange Rates.shift
  rw [t,Int.cast_sub,Int.cast_sub]
  ring

theorem match_tr {z : ℕ} (a x : ℕ) {r : ℝ} (h : Coeff.applies z r) :
    P16.S * (D.tr a x z).v r = D.value a x r := by
  have p : P16.S * (D.tr a x z).v r = (D.poly a x z).atR r := by
    change P16.S * (1/P16.S * _) = _
    field_simp [P16.pos.ne']
    rfl
  rw [p,value]
  rcases h with ⟨rfl,h⟩|⟨rfl,_,h⟩|⟨rfl,h⟩
  · rw [if_pos (show r ≤ Face.C by unfold Face.C;linarith)]
  · rw [if_pos h];rfl
  · rw [if_neg h.not_ge]

theorem width (s : Spec) (z : ℕ) : P16.S*(D.axis s z).w = D.weight s := by
  change P16.S*(D.weight s/P16.S) = _
  field_simp [P16.pos.ne']

theorem regular (s : Spec) (z : ℕ) {r : ℝ} (hr : 0<r) : (D.axis s z).At r :=
  (D.t.c D.L).branch_at _ _ hr ((RP.jet_at _ r).scale _)

theorem covers {r u v : ℝ} (g : D.goal r u v) (s : Spec) (h : s.Valid D.p) :
    D.p.book.plane.corner D.exchange s.l s.a s.b s.c s.w r u v +
    D.p.book.plane.corner D.exchange s.m s.b s.c s.a s.x u v r +
    D.p.book.plane.corner D.exchange s.n s.c s.a s.b s.y v r u ≤
      P16.S*(D.t.c D.L).price.F r u v + D.p.book.plane.fee := by
  have a := D.p.edge_half s.face s.x
  have b := D.p.edge_half s.next.face s.y
  have c := D.p.edge_half s.next.next.face s.w
  have m := g s h
  simp only [Plane.corner,Plane.part,Plane.wire,exchange,score,raw,weight,
    Spec.fee,Spec.portion,Spec.face,Spec.next,Rates.edge,Book.plane,Int.cast_add,Int.cast_sub] at a b c m ⊢
  linear_combination a + b + c + m
end
end Plan
end T31.Rims
