module
public import T31.PlainProof

@[expose] public section
noncomputable section
namespace T31.Labels.Plain
open Finset Face CaseGeometry
variable {Y : Config} {A : Faceted Y} {σ : Numbering}
variable {p : Table} {price : Price} {T : Functions} {c : Cert}

private theorem net_nil (p : Table) (c : Cert) : net p c [] = 0 := by
  let k := offset*10000000000
  change Int.ofNat 0 - Int.ofNat (0*k) = 0
  rw [zero_mul];rfl

theorem subtotal (h : TableOK p.rates price T) (geo : Geometry A) (b : Bounds31 Y) (σ : Numbering)
    (c : Cert) (ts : List Trio) (row : ∀ t ∈ ts, (t.i < 31 ∧ t.j < 31 ∧ t.k < 31) ∧ tile σ t ∈ A.tiles) :
    (net p c ts:ℝ) ≤ P16.S * ((guide p c).D *
      (P16.S * ((ts.map (tile σ)).map (price.tileValue A)).sum) +
      ((ts.map (tile σ)).map (Corners.bill (tilted Y (guide p c) σ) A)).sum +
      ((ts.flatMap arrows).map (edgeDue Y T (guide p c) σ)).sum) := by
  induction ts with
  | nil => rw [net_nil];simp
  | cons t ts ih =>
    have e := row t List.mem_cons_self
    have single_ok : (sum p.rates [choice c t]).ok = true := by
      change (decide (z c t.i t.j t.k < 72 ∧ z c t.j t.k t.i < 72 ∧ z c t.k t.i t.j < 72) && true) = true
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true ⟨(label_ok p c t.i t.j t.k).1,(label_ok p c t.j t.k t.i).1,(label_ok p c t.k t.i t.j).1⟩,rfl⟩
    have a := single h geo b σ (guide p c) t e.1 e.2 [choice c t] single_ok rfl
    have u := ih (fun z hz => row z (List.mem_cons_of_mem _ hz))
    rw [total_step]
    simp only [Int.cast_add,List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
    exact (add_le_add a u).trans_eq (by ring)

theorem accepted (h : TableOK p.rates price T) (geo : Geometry A) (b : Bounds31 Y)
    (r : Realizes A σ c.code) (ok : accept p c = true) : 385.530839 < energy Y := by
  have a := subtotal h geo b σ c (faces c.code) (fun t ht => ⟨r.indices t ht,r.tile_mem ht⟩)
  have f := transfer_cancel r T (guide p c)
  unfold darts at f
  rw [(r.tiles.map (price.tileValue A)).sum_eq,(r.tiles.map (Corners.bill (tilted Y (guide p c) σ) A)).sum_eq,
    sum_map_toList,sum_map_toList,f,add_zero] at a
  unfold tilted at a
  rw [Corners.weighted A geo,amount_sum] at a
  refine close_arith h.baseline (price.hull_bound A geo h.harmonic) (by exact Nat.one_pos) ?_ a
  simp only [accept,decide_eq_true_eq] at ok
  simpa only [guide,Int.ofNat_eq_natCast,Nat.cast_one,mul_one,Table.rates] using ok

theorem rejected_minimum (h : TableOK p.rates price T) (geo : Geometry A) (b : Bounds31 Y)
    {ws : List Cert} (ok : ws.all (accept p) = true) (mem : c ∈ ws)
    (r : Realizes A σ c.code) : ¬ minimizes Y := by
  intro hy
  have a := accepted h geo b r (List.all_eq_true.mp ok c mem)
  linarith [Orbit.minimum_ceiling hy]
end T31.Labels.Plain

-- The local theorem audit includes private lemmas.
