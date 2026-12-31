module
public import T31.ColumnDot
public import T31.Endpoint4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

theorem multi_pass {g : QBGrid} {p : TP} {v : VP} {h k r i : ℕ} {d : Data}
    (a : GeoColumns g) (ok : multiOK d i p v g = true)
    (q : atN (get 168 p.values r) 40 0 = selectKey h k) : PriceDot g v p.values d i r := by
  unfold multiOK at ok
  obtain ⟨mid,last⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨mid,hd⟩ := Bool.and_eq_true_iff.mp mid
  obtain ⟨nn,size⟩ := Bool.and_eq_true_iff.mp mid
  have b : RowsOK v := by
    refine ⟨Nat.le_of_ble_eq_true nn,fun j hj => ?_⟩
    obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp (unbind (forall_ok hd j hj))
    exact readAxis (Nat.le_of_ble_eq_true l) (Nat.le_of_ble_eq_true u)
  have t : p.values >>> (168*g.g.n) = 0 := Nat.eq_of_beq_eq_true size
  rw [Nat.shiftRight_eq_div_pow,pow_mul] at t
  exact dot_ok a b ((Nat.div_eq_zero_iff.mp t).resolve_left (by positivity)) (unbind last) q

theorem node_sum {g : QBGrid} {v : VP} {r : ℕ} (a : RowsOK v) :
    money g v r = (∑ i ∈ nodesOn g v r 0, costN g (nodeR v i) r) +
      (∑ i ∈ nodesOn g v r 1, costN g (nodeR v i) r) +
      (∑ i ∈ nodesOn g v r 2, costN g (nodeR v i) r) := by
  unfold money nodesOn
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := a.2 i (mem_range.mp hi)
  have hx : axisN (nodeR v i) = 0 ∨ axisN (nodeR v i) = 1 ∨ axisN (nodeR v i) = 2 := by omega
  rcases hx with e|e|e <;> simp [e]

def Found (g : QBGrid) (v : VP) (r k j : ℕ) :=
  j<v.nn ∧ hitN g (nodeR v j) r ∧ axisN (nodeR v j) = k

theorem unique_node {g : QBGrid} {v : VP} {r k : ℕ} (a : (nodesOn g v r k).card = 1) :
    ∃ j, Found g v r k j ∧ (∑ i ∈ nodesOn g v r k, costN g (nodeR v i) r) = costN g (nodeR v j) r := by
  obtain ⟨j,f⟩ := card_eq_one.mp a
  have h : j ∈ nodesOn g v r k := by rw [f];simp
  simp only [nodesOn,mem_filter,mem_range] at h
  exact ⟨j,h,by rw [f,sum_singleton]⟩

theorem price_rows {g : QBGrid} {v : VP} {r i x : ℕ} {d : Data} (ok : PriceDot g v x d i r) :
    ∃ a b c, Found g v r 0 a ∧ Found g v r 1 b ∧ Found g v r 2 c ∧
      (costN g (nodeR v a) r + costN g (nodeR v b) r + costN g (nodeR v c) r) + (off-3*ctr)*unit ≤
      lanePrice x r * unit + angN d i g.g r := by
  obtain ⟨a,u,r0⟩ := unique_node ok.unique0
  obtain ⟨b,v',r1⟩ := unique_node ok.unique1
  obtain ⟨c,w,r2⟩ := unique_node ok.unique2
  have z := ok.paid
  unfold dueN at z
  rw [node_sum ok.rows,r0,r1,r2] at z
  exact ⟨a,b,c,u,v',w,z⟩

end
end T31.One.Lane
