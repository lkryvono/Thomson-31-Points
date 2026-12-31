module
public import T31.Certificates.Bank.Bank13

@[expose] public section
set_option maxHeartbeats 1500000
namespace T31.Axes
open Rims Outer Face Words Speed
noncomputable section

/-- At each endpoint only the difference (tax − 2 * fee) affects the
transfer test. Keep one representative for each distinct difference. -/
structure Register where
  shelf : Shelf
  dues : List (RP × ℤ)
def Register.charge (r : Register) (p : RP × ℤ) :=
  Rims.node (get r.shelf.point 0) ((p.1.add p.1).below p.2)
def Register.valid (r : Register) (T : Outer.Table) (L : Radius) :=
  r.shelf.band.bounds && r.shelf.base T L &&
    r.shelf.polys.all (r.shelf.item T L) && r.dues.all r.charge
theorem Register.tick {r : Register} {T : Outer.Table} {L : Radius}
    (h : r.valid T L = true) {a : Tag} {w k y : ℕ} (u : a.band = r.shelf.band)
    (v : a.poly ∈ r.shelf.polys) (line : a.intercept w k = true)
    (pay : (a.poly,a.tax - 2*amount y) ∈ r.dues) :
    a.tick T L r.shelf.point w k y r.shelf.side = true := by
  simp only [valid,Bool.and_eq_true] at h
  exact r.shelf.tick T L h.1.1.2 h.1.2 _ u v
    ((Bool.and_eq_true _ _).mpr ⟨line,List.all_eq_true.mp h.2 _ pay⟩)

structure Line where
  W : ℕ
  k : ℕ
  coeff : ℕ
  degree : ℕ
  cost : ℤ
def Line.valid (l : Line) :=
  Nat.beq (G.slope l.W l.k) l.coeff && Nat.blt 0 l.degree &&
    decide ((amount (G.bias l.W l.k)+l.cost)*((l.degree:ℤ)*10000000) + (l.coeff:ℤ)*(2*FP.πup) ≤ 0)
theorem Line.intercept {a : Tag} {w k : ℕ} (h : Line.valid ⟨w,k,a.coeff,a.degree,a.cost⟩ = true) :
    a.intercept w k = true := h
abbrev Files := List Register
def Files.Good (l : Files) (t : Outer.Table) (r : Radius) := ∀ p ∈ l, Register.valid p t r = true
theorem Files.unit {p : Register} {t : Outer.Table} {r : Radius} (h : Register.valid p t r = true) :
    Files.Good [p] t r := by simpa [Files.Good]
theorem Files.add {x y : Files} {t : Outer.Table} {r : Radius} (u : Files.Good x t r)
    (v : Files.Good y t r) : Files.Good (x++y) t r := by
  intro p h
  rcases List.mem_append.mp h with e|e
  · exact u p e
  · exact v p e
end
end T31.Axes

-- The local theorem audit includes private lemmas.
