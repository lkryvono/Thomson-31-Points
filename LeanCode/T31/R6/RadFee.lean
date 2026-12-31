module
public import T31.R6.Fan

@[expose] public section
namespace T31.Rims
open Wide CAP Vec
set_option maxHeartbeats 1300000
abbrev unitBall : ℕ := 1099511627776

/-- B includes all the star terms. e stores the signed four-color shifts. -/
structure Rates where
  book : Book
  e : ℕ

namespace Rates
variable (p : Rates)
def e4 (i j k w : ℕ) : ℤ := (slot 41 p.e (ix4 i j k w):ℤ) - unitBall

def shift (i j k w : ℕ) := p.e4 i j k w - p.e4 j i w k
def edge (f : Face3) (x : ℕ) :=
  p.book.plane.D f.b f.c x f.a + p.book.plane.D f.c f.b f.a x + p.shift f.b f.c f.a x
def price (f : Face3) (x : ℕ) : ℤ := (p.edge f x + 1) / 2

def pay (R i x : ℕ) : ℤ := (slot 41 R (Nat.add (Nat.mul 5 i) x):ℤ) - unitBall

def possible (f : Face3) (x : ℕ) :=
  mark f.a + mark f.b + mark f.c + mark x ≤ p.book.cap

def cost (R : ℕ) (f : Face3) (x : ℕ) :=
  if Nat.ble (mark f.a + mark f.b + mark f.c + mark x) p.book.cap then
    ((A:ℤ)+S*(p.price f x - pay R f.a x)).toNat else 0

def maximum (f : ℕ → ℕ) := max (max (max (max (f 0) (f 1)) (f 2)) (f 3)) (f 4)
def rad (R d i : ℕ) := maximum (p.cost R ((Face3.read i).pick d))
def line (R d : ℕ) := pack (p.rad R d) n

theorem edge_half (f : Face3) (x : ℕ) : (p.edge f x:ℝ)/2 ≤ p.price f x := by
  have a : p.edge f x ≤ 2*p.price f x := by unfold price;omega
  have b : (p.edge f x:ℝ) ≤ 2*p.price f x := by exact_mod_cast a
  linarith

theorem cost_bound (R : ℕ) (f : Face3) (x : ℕ) : p.cost R f x ≤ U := by
  have dh (a b c d) : -(unitBall:ℤ) ≤ p.book.plane.D a b c d ∧
      p.book.plane.D a b c d ≤ unitBall := by
    change -(unitBall:ℤ) ≤ (p.book.dv a b c d:ℤ) - half ∧
      (p.book.dv a b c d:ℤ) - half ≤ unitBall
    have q : p.book.dv a b c d < 2199023255552 := by
      unfold Book.dv;split
      · decide
      exact slot_lt 41 _ _
    norm_num [unitBall,half];omega
  have h1 := (dh f.b f.c x f.a).2
  have h2 := (dh f.c f.b f.a x).2
  have z : slot 41 p.e (ix4 f.b f.c f.a x) < 2199023255552 := slot_lt _ _ _
  unfold cost
  split
  · apply Int.toNat_le.mpr
    unfold price edge shift e4 pay
    norm_num [A,U,S,unitBall] at *
    omega
  · exact Nat.zero_le _

theorem maximum_le {f : ℕ → ℕ} (h : ∀ i, f i ≤ U) : maximum f ≤ U :=
  max_le (max_le (max_le (max_le (h 0) (h 1)) (h 2)) (h 3)) (h 4)
theorem le_maximum (f : ℕ → ℕ) {x : ℕ} (h : x<5) : f x ≤ maximum f := by
  unfold maximum
  interval_cases x <;> omega
theorem line_ok (R d : ℕ) : Fits (p.line R d) U ∧
    ∀ j, j<n → atL (p.line R d) j = p.rad R d j :=
  fits _ (fun j _ => maximum_le (p.cost_bound _ _)) (by decide) (pack_ok _ _)

theorem line_lb {R d j x : ℕ} (hj : j<n) {f : Face3} (hf : (Face3.read j).pick d = f)
    (hx : x<5) (m : p.possible f x) :
    (A:ℤ) + S*(p.price f x - pay R f.a x) ≤ atL (p.line R d) j := by
  rw [(p.line_ok R d).2 j hj,rad,hf]
  have z := le_maximum (p.cost R f) hx
  apply le_trans _ (Int.ofNat_le.mpr z)
  rw [cost,if_pos (Nat.ble_eq.mpr m)]
  exact Int.self_le_toNat _

end Rates
end T31.Rims
