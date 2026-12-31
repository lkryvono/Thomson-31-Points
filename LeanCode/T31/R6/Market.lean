module
public import T31.R6.Fold

@[expose] public section
namespace T31.Wide
open CAP Rims Finset
set_option maxHeartbeats 1800000
abbrev half : ℕ := 1099511627776

def ix (a b c : ℕ) := Nat.add (Nat.mul 25 a) (Nat.add (Nat.mul 5 b) c)
def ix4 (a b c d : ℕ) := Nat.add (Nat.mul 125 a) (ix b c d)
def ix5 (a b c d e : ℕ) := Nat.add (Nat.mul 625 a) (ix4 b c d e)
structure Book where
  cap : ℕ
  fee : ℤ
  base : ℤ
  labels : ℕ → List ℕ
  W : ℕ → ℤ
  Q : ℕ → ℤ
  cb : ℕ
  db : ℕ
  zb : ℕ

namespace Book
variable (B : Book)
def cv (l b c : ℕ) := slot 42 B.cb (ix l b c)
def dv (a b w c : ℕ) := if Nat.beq B.db 0 then half else slot 41 B.db (ix4 a b w c)
def zv (a w b c y : ℕ) := if Nat.beq B.zb 0 then half else slot 41 B.zb (ix5 a w b c y)
def coeff (a w b c y : ℕ) := Nat.add (B.dv a b w c) (B.zv a w b c y)
def plane : Plane where
  cap := B.cap
  fee := B.fee
  base := B.base
  labels a l := l ∈ B.labels a
  W := B.W
  Q := B.Q
  C l b c := B.cv l b c - (bias:ℤ)
  D a b w c := B.dv a b w c - (half:ℤ)
  Z a w b c y := B.zv a w b c y - (half:ℤ)

def extra (d a : ℕ) := runs (quad d (B.coeff a)) d
def cost (d l : ℕ) := runs (pair d (B.cv l)) d
def line (d b : ℕ) := rep (5^d) b
def rows (d adj : ℕ) : List ℕ → ℕ
  | [] => 0
  | l::ls => Nat.lor (Nat.add adj (B.cost d l)) (rows d adj ls)
def gate (a d b : ℕ) :=
  check (5^d) (Nat.lor (bad d a B.cap)
    (B.rows d (Nat.add (line d b) (B.extra d a)) (B.labels a)))

variable {B} {a d b : ℕ} {u : Word}
theorem coeff_le (B : Book) (a w i j y : ℕ) : B.coeff a w i j y ≤ size := by
  have t : B.dv a i w j < 2199023255552 := by
    unfold dv;split
    · decide
    exact slot_lt 41 _ _
  have s : B.zv a w i j y < 2199023255552 := by
    unfold zv;split
    · decide
    exact slot_lt 41 _ _
  change B.dv a i w j + B.zv a w i j y ≤ 4398046511104
  omega

theorem rows_ok {p i : ℕ} {ls : List ℕ} (h : tag (B.rows d p ls) i) :
    ∃ l ∈ ls, tag (p + B.cost d l) i := by
  induction ls with
  | nil => simp [tag,rows,slot_eq] at h
  | cons l ls ih =>
    rcases tag_or.mp h with w|w
    · exact ⟨l,List.mem_cons_self,w⟩
    obtain ⟨k,hk,h⟩ := ih w
    exact ⟨k,List.mem_cons_of_mem _ hk,h⟩

theorem read (h : Good B.cap a d u) (hd : 0<d) (ht : d≤8) (hb : b ≤ top)
    (l : ℕ) (tagged : tag (line d b + B.extra d a + B.cost d l) (idx u d)) :
    (top:ℤ) - b - d * (size:ℤ) ≤ ∑ t ∈ range d, B.plane.price l a u t := by
  have r := repeat_ok (5^d) (a:=b) (lt_of_le_of_lt hb (by decide))
  have p : Has d u (line d b) b b := ⟨r.1,r.2 _ (idx_lt h.small d)⟩
  let f (t : ℕ) := B.coeff a (u t) (u (t+1)) (u (t+2)) (u (t+3))
  let g (t : ℕ) := B.cv l (u t) (u (t+1))
  have e : Has d u (B.extra d a) (∑ t ∈ range d, f t) (d*size) :=
    run_sum h ht (X:=quad d (B.coeff a)) (f:=f) (quad_lane h hd _ (coeff_le B a))
  have k : Has d u (B.cost d l) (∑ t ∈ range d, g t) (d*size) :=
    run_sum h ht (X:=pair d (B.cv l)) (f:=g)
      (pair_lane h hd _ (fun i j => (slot_lt 42 B.cb (ix l i j)).le))
  have bound : b + d*size + d*size < 2^wd := by unfold top at hb;norm_num [size,wd];omega
  have sg := ((p.add e h.small (by omega)).add k h.small bound).eq
  have good := tag_ge tagged
  rw [sg] at good
  have cost (t) : B.plane.price l a u t = (f t:ℤ) + g (t+1) - size := by
    unfold Plane.price Plane.unitCost Plane.part plane f g coeff
    dsimp only
    rw [show ∀ x y, Nat.add x y = x+y from fun _ _ => rfl,Int.natCast_add]
    norm_num [size,bias,half]
    ring
  have sh : (∑ t ∈ range d, g (t+1)) = ∑ t ∈ range d, g t := by
    have e : g d = g 0 := by
      have h0 := h.wrap d
      have h1 := h.wrap (d+1)
      rw [Nat.mod_self] at h0
      rw [Nat.add_comm, Nat.add_mod_right,h.wrap] at h1
      rw [Nat.add_comm 1 d] at h1
      unfold g;rw [← h0,← h1]
    have eq := sum_range_succ' g d
    rw [sum_range_succ,e] at eq
    exact (add_right_cancel eq).symm
  simp_rw [cost]
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Nat.cast_sum,← Nat.cast_sum,sh]
  omega

theorem words {r : Line} (hd : 0<d) (ht : d≤8) (hb : b ≤ top)
    (price : r.eval a d ≤ (top:ℤ) - b - d * (size:ℤ))
    (theta : ∀ l ∈ B.labels a, 2 * Real.pi * B.W l ≤ d * (B.Q l:ℝ))
    (pass : B.gate a d b = true) : B.plane.Words r a d := by
  intro u h
  have valid : Good B.cap a d u := h
  have z := tag_check pass (idx_lt h.small d)
  obtain ⟨l,hl,e⟩ := rows_ok (B:=B) (d:=d)
    ((tag_or.mp z).resolve_left (not_bad valid hd ht))
  exact ⟨l,hl,theta l hl,price.trans (read valid hd ht hb l e)⟩
end Book
end T31.Wide
