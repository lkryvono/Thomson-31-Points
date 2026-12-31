module
public import T31.LabelSum

@[expose] public section
noncomputable section
namespace T31.Labels
open Finset Face CaseGeometry
variable {Y : Config} {A : Faceted Y} {σ : Numbering} {s : ℕ}
variable {P : Rates} {p : Price} {T : Functions}
set_option maxHeartbeats 800000

theorem subtotal (h : TableOK P p T) (geo : Geometry A) (b : Bounds31 Y) (σ : Numbering)
    (g : Guide) (ts : List Trio) (l : ℕ)
    (row : ∀ t ∈ ts, (t.i < 31 ∧ t.j < 31 ∧ t.k < 31) ∧ tile σ t ∈ A.tiles)
    (ok : (run P g ts l).ok = true) :
    ((run P g ts l).val:ℝ) ≤ P16.S * (g.D *
      (P16.S * ((ts.map (tile σ)).map (p.tileValue A)).sum) +
      ((ts.map (tile σ)).map (Corners.bill (tilted Y g σ) A)).sum +
      ((ts.flatMap arrows).map (edgeDue Y T g σ)).sum) := by
  induction ts generalizing l with
  | nil => simp [run]
  | cons t ts ih =>
    simp only [run,Bool.and_eq_true,beq_iff_eq] at ok
    have e := row t List.mem_cons_self
    have a := single h geo b σ g t e.1 e.2 (head l) ok.1.1 ok.1.2
    have c := ih (tail l) (fun u hu => row u (List.mem_cons_of_mem _ hu)) ok.2
    simp only [run,Int.cast_add,List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
    exact (add_le_add a c).trans_eq (by ring)

theorem run_bound (h : TableOK P p T) (geo : Geometry A) (b : Bounds31 Y) (r : Realizes A σ s)
    (g : Guide) (l : ℕ) (ok : (run P g (faces s) l).ok = true) :
    ((run P g (faces s) l).val : ℝ) ≤ P16.S *
      (g.D * (P16.S * (∑ t ∈ A.tiles, p.tileValue A t)) + wage g 31 * (2 * Real.pi)) := by
  have a := subtotal h geo b σ g (faces s) l (fun t ht => ⟨r.indices t ht,r.tile_mem ht⟩) ok
  have c := transfer_cancel r T g
  unfold darts at c
  rw [(r.tiles.map (p.tileValue A)).sum_eq,(r.tiles.map (Corners.bill (tilted Y g σ) A)).sum_eq,
    sum_map_toList,sum_map_toList,c,add_zero] at a
  unfold tilted at a
  rw [Corners.weighted A geo,amount_sum] at a
  exact a

theorem close_arith {n a : ℕ} {u k : ℤ} {B E f : ℝ}
    (base : (k : ℝ) ≤ P16.S*(B-385.530839)) (total : B+f ≤ E)
    (positive : 0 < n) (gain : 62831853072 * Int.ofNat a < k * Int.ofNat n * 10000000000 + u)
    (bound : (u:ℝ) ≤ P16.S * ((n:ℝ) * (P16.S*f) + a * (2 * Real.pi))) : 385.530839 < E := by
  have cost : P16.S * (a * (2*Real.pi)) ≤ 62831853072 * (a:ℝ) := by
    have t := mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (Nat.cast_nonneg a)
    unfold P16.S
    linarith
  have margin : 62831853072 * (a:ℝ) < k * (n:ℝ) * P16.S + u := by
    unfold P16.S
    norm_num
    exact_mod_cast gain
  have n0 : 0 < (n:ℝ) := by exact_mod_cast positive
  have base' := mul_le_mul_of_nonneg_right base (mul_pos n0 P16.pos).le
  have lt : 385.530839 < B + f := by
    apply (mul_lt_mul_iff_right₀ (mul_pos n0 (mul_pos P16.pos P16.pos))).mp
    linarith only [base',cost,margin,bound]
  exact lt.trans_le total

theorem checked (h : TableOK P p T) (geo : Geometry A) (b : Bounds31 Y) (r : Realizes A σ s)
    {g : Guide} {l : ℕ} (ok : check P g s l = true) : 385.530839 < energy Y := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact close_arith h.baseline (p.hull_bound A geo h.harmonic) ok.2.1 ok.2.2 (run_bound h geo b r g l ok.1)

/-- Both a point mass and a mixture use the same test. -/
theorem accepted (h : TableOK P p T) (geo : Geometry A) (b : Bounds31 Y) {w : Record}
    (r : Realizes A σ w.code) (ok : accept P w = true) : 385.530839 < energy Y :=
  checked h geo b r (g:=guide w.D w.w w.e) (l:=w.l) ok

theorem rejected_minimum (h : TableOK P p T) (geo : Geometry A) (b : Bounds31 Y)
    {ws : List Record} (ok : ws.all (accept P) = true) {w : Record} (mem : w ∈ ws)
    (r : Realizes A σ w.code) : ¬ minimizes Y := by
  intro hy
  have a := accepted h geo b r (List.all_eq_true.mp ok w mem)
  linarith [Orbit.minimum_ceiling hy]
end T31.Labels

-- The local theorem audit includes private lemmas.
