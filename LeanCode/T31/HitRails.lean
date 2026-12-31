module
public import T31.R6.Knots
public import T31.Certificates.Raw.Raw16
public import T31.Face13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Axes
open Rims Outer Face Speed
noncomputable section

def value (x : ℕ) := (x:ℤ)-(Speed.C:ℤ)
def get (n i : ℕ) := value (at64 n i)
theorem real_value (x : ℕ) : dec (value x) = Fix.v x := by
  unfold dec value Fix.v
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast];rfl
theorem real_get (n i : ℕ) : dec (get n i) = Fix.v (at64 n i) := real_value _

def tip16 (n : ℕ) : Outer.Knot := ⟨get n 0,get n 1,get n 2,get n 4,get n 5⟩
def tip13 (n : ℕ) : Outer.Knot := ⟨get n 0,get n 1,get n 2,get n 3,value (at64 n 3+1)⟩
def band16 (a b : ℤ) (n : ℕ) : Outer.Band :=
  ⟨a,b,get n 0,get n 1,get n 2,get n 3,get n 4,get n 5,get n 6,get n 9,get n 10,get n 11⟩

variable {T : Outer.Table} {L : Radius} {z n : ℕ} {a b : ℤ} {r : ℝ}

theorem node16 (cert : Outer.verify T.h T.raw = true) (check : T.endpoint L z (tip16 n) = true)
    (hp : 0<Fix.v (at64 n 0)) (tr : Jet) (w : ℝ) :
    Fix.Node n ((T.c L).branch z tr w) (Fix.v (at64 n 0)) := by
  have h := T.hit (L:=L) (z:=z) cert (i:=tip16 n) (by simpa only [tip16,real_get] using hp) check
  simp only [tip16,real_get] at h
  exact ⟨rfl,h.φ,h.β,h.μ⟩

theorem node13 (cert : Outer.verify T.h T.raw = true) (check : T.endpoint L z (tip13 n) = true)
    (hp : 0<Fix.v (at64 n 0)) (tr : Jet) (w : ℝ) :
    Fix.G13.Knot n ((T.c L).branch z tr w) (Fix.v (at64 n 0)) := by
  have h := T.hit (L:=L) (z:=z) cert (i:=tip13 n) (by simpa only [tip13,real_get] using hp) check
  simp only [tip13,real_get,real_value] at h
  exact ⟨rfl,h.φ,h.β,fun _ => h.μ⟩

theorem range16 (cert : Outer.verify T.h T.raw = true) (check : T.span L z (band16 a b n) = true)
    (hp : 0<r) (ha : dec a ≤ r) (hb : r ≤ dec b) (tr : Jet) (w : ℝ)
    (ht : tr.dd r ≤ Fix.v (at64 n 7)) :
    Fix.Cell n ((T.c L).branch z tr w) r := by
  have h := T.rail cert check hp ha hb
  simp only [band16,real_get] at h
  exact ⟨fun _ => h.φ,fun _ => h.β,fun _ => h.μ,fun _ => h.μ2,
    fun _ => ht,fun _ => h.β0,fun _ => h.μ0⟩

theorem range13 (cert : Outer.verify T.h T.raw = true) {B : Outer.Band}
    (check : T.span L z B = true) (hp : 0<r) (ha : dec B.a ≤ r) (hb : r ≤ dec B.b)
    (tr : Jet) (w : ℝ) (coord : Fix.Fits (iv n 4) r)
    (hφ : dec B.A + tr.dd r ≤ Fix.v (at64 n 6)) (hβ : dec B.b0 ≤ Fix.v (at64 n 7))
    (hl : Fix.v (at64 n 8) ≤ dec B.l) (hu : dec B.u ≤ Fix.v (at64 n 9))
    (hb2 : dec B.bu ≤ Fix.v (at64 n 10)) (hml : Fix.v (at64 n 11) ≤ dec B.ml)
    (hmu : dec B.mu ≤ Fix.v (at64 n 12)) (hq : dec B.qu ≤ Fix.v (at64 n 13)) :
    Fix.G13.Data n ((T.c L).branch z tr w) r := by
  have h := T.rail cert check hp ha hb
  exact ⟨coord,(add_le_add h.φ le_rfl).trans hφ,h.β0.trans hβ,
    fun _ => ⟨hl.trans h.μ0.1,h.μ0.2.trans hu⟩,h.β.2.trans hb2,
    fun _ => ⟨hml.trans h.μ.1,h.μ.2.trans hmu⟩,h.μ2.2.trans hq⟩
end
end T31.Axes
