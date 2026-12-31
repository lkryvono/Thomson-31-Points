module
public import T31.BillFields

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

open Form CaseGeometry
variable {d : Data} {Y : Config} {A : Faceted Y}

theorem row_physical (g : admissible Y) (code : HasCode A d) (hk : knots d = true)
    (s : Span Y d) {dr : ℕ} (a : dr<174) :
    rowCost d dr (at40 d.h (orient d dr 2)) (sideR Y d dr) (nextR Y d dr) (lastR Y d dr) =
      physicalSide s dr := by
  let n := dr/2
  have b : n<87 := by unfold n;omega
  change (point (fees d dr (length Y d n)) (length Y d n) _ _).cost _ = _
  rw [point_rotate _ _ g,weight_ang code a]
  unfold fees
  dsimp only
  rw [vecAt_real s b hk,mainP_real g,span_equal s b hk,span_equal s b hk,span_equal s b hk,span_equal s b hk]
  unfold physicalSide vertexPrice bonus
  dsimp only
  change _ = _ + if linked d n then _ else _
  cases l : linked d n
  · simp only [n,Bool.false_eq_true,if_false,zero_mul,add_zero]
  simp only [if_true,core,length]
  by_cases z : dr%2=0 <;> simp only [z,if_true,if_false] <;> ring

theorem row_cycle {x y z : ℕ} (a : cyclic d x y = true) (b : cyclic d y z = true)
    (c : cyclic d z x = true) :
    nextR Y d x = sideR Y d y ∧ lastR Y d x = sideR Y d z := by
  rw [(dart_values d y Y).1,(dart_values d z Y).1]
  unfold nextR lastR vtx
  rw [(cyc_info a).2.1,(cyc_info a).2.2,(cyc_info b).2.1,(cyc_info c).2.1]
  exact ⟨rfl,rfl⟩

theorem one_cyclic (g : admissible Y) (code : HasCode A d) (hk : knots d = true)
    (s : Span Y d) {x y z : ℕ} (a : cyclic d x y = true) (b : cyclic d y z = true)
    (c : cyclic d z x = true) :
    rowCost d x (at40 d.h (orient d x 2)) (sideR Y d x) (sideR Y d y) (sideR Y d z) =
      physicalSide s x := by
  obtain ⟨m,n⟩ := row_cycle (Y:=Y) a b c
  rw [← m,← n]
  exact row_physical g code hk s (cyc_info a).1

theorem bill_price {q : B4.Pack} (hg : Ready31 A) (code : HasCode A q.r.d)
    (ht : topology q.r.d = true) (h : knots q.r.d = true) (s : Span Y q.r.d)
    {i : ℕ} (hi : i<58) :
    billP q.r.d i (xyz q Y i 0) (xyz q Y i 1) (xyz q Y i 2) = T31.One.price (q:=q) s i := by
  obtain ⟨a,b,c⟩ := cyclic_dir ht hi
  rw [bill_split,T31.One.price,Fin.sum_univ_three]
  unfold xyz weight
  rw [one_cyclic hg.geo.admiss code h s a b c,one_cyclic hg.geo.admiss code h s b c a,
    one_cyclic hg.geo.admiss code h s c a b]
  rfl

end
end T31.One.Lane
