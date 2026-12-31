module
public import T31.LocalRows

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

open Set

variable {d : Data} {Y : Config} {i j : ℕ} {r t s : ℝ}

theorem knots_lt (h : knots d = true) (b : i+1<d.k) : knot d i < knot d (i+1) := by
  simp only [knots,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  have t := forall_ok h.2 i (show i < d.k-1 by omega)
  have t := Nat.le_of_ble_eq_true t
  change 128+geometry d i ≤ geometry d (i+1) at t
  have u : geometry d i = at40 d.kn i := by
    have e : Nat.beq i (d.k-1) = false := Bool.eq_false_iff.mpr (fun x => by
      have := Nat.eq_of_beq_eq_true x;omega)
    unfold geometry
    rw [show Nat.sub d.k 1 = d.k-1 from rfl,e];rfl
  have v : geometry d (i+1) ≤ at40 d.kn (i+1) := by
    unfold geometry
    cases z : Nat.beq (i+1) (Nat.sub d.k 1)
    · exact le_rfl
    have x := Nat.eq_of_beq_eq_true z
    rw [x]
    exact h.1.2
  rw [u] at t
  unfold knot
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) scale_pos

theorem knots_le (h : knots d = true) (u : i≤j) (v : j<d.k) : knot d i ≤ knot d j := by
  induction j, u using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact le_trans (ih (by omega)) (knots_lt h v).le

structure Piece (d : Data) (r : ℝ) (i : ℕ) (u : ℝ) : Prop where
  last : i+1<d.k
  pos : inside u
  atR : r = mixR u (knot d i) (knot d (i+1))

def pieceMix (f : ℕ → ℝ) (i : ℕ) (t : ℝ) := mixR t (f i) (f (i+1))
def pieceFun (d : Data) (f : ℕ → ℝ) (r : ℝ) : ℝ := by
  classical
  exact if h : ∃ z : ℕ × ℝ, Piece d r z.1 z.2 then pieceMix f h.choose.1 h.choose.2 else 0

theorem Piece.bounds (a : Piece d r i t) (h : knots d = true) : r ∈ Icc (knot d i) (knot d (i+1)) :=
  a.atR.symm ▸ mix_in (knots_lt h a.last).le a.pos

theorem Piece.same (h : knots d = true) (a : Piece d r i t) (b : Piece d r i s) : t=s := by
  have eq := a.atR.symm.trans b.atR
  unfold mixR at eq
  have u : (t-s)*(knot d (i+1)-knot d i) = 0 := by linarith only [eq]
  exact sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right (sub_pos.mpr (knots_lt h a.last)).ne')

theorem Piece.cross (h : knots d = true) (a : Piece d r i t) (b : Piece d r j s)
    (lt : i<j) (f : ℕ → ℝ) : pieceMix f i t = pieceMix f j s := by
  have e := (b.bounds h).1.trans (a.bounds h).2
  have eq : i+1=j := by
    by_contra! p
    have := b.last
    have l := knots_lt (i:=i+1) h (by omega)
    exact (l.trans_le (knots_le h (by omega : i+1+1 ≤ j) (by have := b.last;omega))).not_ge e
  subst j
  have rx : r = knot d (i+1) := le_antisymm (a.bounds h).2 (b.bounds h).1
  have u : t = 1 := Piece.same h a ⟨a.last,in1,by simpa [mixR] using rx⟩
  have v : s = 0 := Piece.same h b ⟨b.last,in0,by simpa [mixR] using rx⟩
  simp [pieceMix,u,v,mixR]

theorem Piece.eval (a : Piece d r i t) (h : knots d = true) (f : ℕ → ℝ) :
    pieceFun d f r = pieceMix f i t := by
  classical
  have ex : ∃ z : ℕ × ℝ, Piece d r z.1 z.2 := ⟨(i,t),a⟩
  unfold pieceFun
  rw [dif_pos ex]
  generalize he : ex.choose = p
  have z := ex.choose_spec
  rw [he] at z
  rcases p with ⟨j,s⟩
  change pieceMix f j s = _
  change Piece d r j s at z
  rcases lt_trichotomy j i with u|u|u
  · exact z.cross h a u f
  · subst j
    rw [z.same h a]
  exact (a.cross h z u f).symm

theorem span_piece (s : Span Y d) {e : ℕ} (a : e<87) : Piece d (length Y d e) (s.i e) (s.u e) :=
  ⟨s.last e a,⟨s.pos e a,s.small e a⟩,s.coord e a⟩

theorem span_equal (s : Span Y d) {e : ℕ} (a : e<87) (h : knots d = true) (f : ℕ → ℝ) :
    pieceFun d f (length Y d e) = s.atEdge e f :=
  (span_piece s a).eval h f

end
end T31.One.Lane
