module
public import T31.Wire16

@[expose] public section
namespace T31.Axes
open Rims Outer Face Lanes
noncomputable section

def Duo.neg (a : Duo) : Duo := ⟨a.short.neg,a.long.neg⟩
def zeroPair : Duo := ⟨RP.con 0,RP.con 0⟩
theorem neg_at (d : Duo) (r : ℝ) : d.neg.funR r = -d.funR r := by
  unfold Duo.funR Duo.neg
  split <;> simp
theorem zero_at (r : ℝ) : zeroPair.funR r = 0 := by
  simp [zeroPair,Duo.funR]

/-- At offset d+u use positive transfer u; below d use its negative. -/
def signs (P : Book) (d k : ℕ) :=
  if d<k then P (k-d) else if k<d then (P (d-k)).neg else zeroPair
theorem flip (P : Book) {i j d : ℕ} (a : i≤d) (b : j≤d) (r : ℝ) :
    fee (signs P d) (j+d-i) r = -fee (signs P d) (i+d-j) r := by
  unfold fee signs
  rcases lt_trichotomy i j with l|rfl|l
  · rw [if_pos (by omega : d < j+d-i),if_neg (by omega : ¬ d < i+d-j),if_pos (by omega : i+d-j<d),
        neg_at,neg_neg,show d-(i+d-j)=j+d-i-d by omega]
  · simp [show i+d-i=d by omega,zero_at]
  · rw [if_neg (by omega : ¬ d < j+d-i),if_pos (by omega : j+d-i<d),if_pos (by omega : d < i+d-j),
        neg_at,show d-(j+d-i)=i+d-j-d by omega]

/-- A common exact polynomial range check for a signed transfer. -/
def within (p : RP) (n a b : ℤ) := Rims.strip a b (p.above n) && Rims.strip a b (p.below (-n))

theorem within_ok {p : RP} {n a b : ℤ} {q : Partition} (h : q.check (within p n) a b = true)
    {r : ℝ} (ha : dec a ≤ r) (hb : r ≤ dec b) : |p.atR r| ≤ n := by
  obtain ⟨x,y,l,u,c⟩ := Partition.hit ha hb h
  rw [within,Bool.and_eq_true] at c
  rw [abs_le]
  exact ⟨by simpa only [Int.cast_neg] using RP.below_ok (strip_ok c.2 l u),RP.above_ok (strip_ok c.1 l u)⟩

def Duo.limited (p : Duo) (n : ℤ) (q t : Partition) :=
  q.check (within p.short n) 5190000000 8520000000 &&
  t.check (within p.long n) 8520000000 10623000000

theorem Duo.bound {p : Duo} {n : ℤ} {q t : Partition} (h : p.limited n q t = true)
    {r : ℝ} (a : r ∈ Set.Icc (0.519:ℝ) 1.0623) : |p.funR r| ≤ n := by
  rw [limited,Bool.and_eq_true] at h
  unfold funR
  have x : dec 5190000000 = 0.519 := by norm_num [dec,P16.S]
  have y : dec 8520000000 = Face.C := by norm_num [dec,P16.S,Face.C]
  have z : dec 10623000000 = 1.0623 := by norm_num [dec,P16.S]
  split
  · exact within_ok h.1 (x.le.trans a.1) (le_trans (by assumption) y.ge)
  · exact within_ok h.2 (y.le.trans (le_of_not_ge (by assumption))) (a.2.trans z.ge)

namespace Source
variable (c : Source)
def health :=
  Nat.ble 2103000000 c.L.n && c.certified && c.outer.correct && Outer.safe c.outer

theorem valid (h : c.health = true) : (c.outer.c c.L).price.Valid := by
  simp only [health,Bool.and_eq_true,Nat.ble_eq] at h
  have e : (2103000000:ℝ) ≤ c.L.n := by exact_mod_cast h.1.1.1
  apply c.outer.validL _ h.1.1.2 h.1.2 h.2
  rw [Radius.len,le_div_iff₀ P16.pos]
  exact le_trans (by norm_num [P16.S,Face.C]) e

theorem base {n : ℤ} (h : c.health = true) (check : c.outer.baseline n = true) :
    (n:ℝ) ≤ P16.S * (c.outer.c c.L).price.base := by
  simp only [health,certified,Outer.verify,Bool.and_eq_true,beq_iff_eq] at h
  exact c.outer.base h.1.1.2.1.1 check
end Source
end
end T31.Axes
