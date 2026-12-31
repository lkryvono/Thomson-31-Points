module
public import T31.ColumnGrid

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

def nodeR (v : VP) (i : ℕ) := atN v.nc 352 i
def nodesOn (g : QBGrid) (v : VP) (r k : ℕ) :=
  (range v.nn).filter (fun i => hitN g (nodeR v i) r ∧ axisN (nodeR v i) = k)
def money (g : QBGrid) (v : VP) (r : ℕ) :=
  ∑ i ∈ range v.nn, if hitN g (nodeR v i) r then costN g (nodeR v i) r else 0
def countN (g : QBGrid) (v : VP) (r : ℕ) :=
  (nodesOn g v r 0).card * 2^120 + (nodesOn g v r 1).card * 2^132 +
   (nodesOn g v r 2).card * 2^144
def rowSum (g : QBGrid) (v : VP) (r : ℕ) := money g v r + countN g v r
def RowsOK (v : VP) := v.nn ≤ 255 ∧ ∀ i, i<v.nn → axisN (nodeR v i) < 3

theorem readAxis {x : ℕ} (a : atN x 16 0 ≤ 28671) (b : 16384 ≤ atN x 16 0) : axisN x < 3 := by
  unfold axisN
  simp only [fetch,pow_zero,Nat.div_one] at *
  norm_num at *
  omega

theorem term_split {g : QBGrid} {r row : ℕ} (s : axisN row < 3) : termN g row r =
    (if hitN g row r then costN g row r else 0) +
    ((if hitN g row r ∧ axisN row = 0 then 2^120 else 0) +
     (if hitN g row r ∧ axisN row = 1 then 2^132 else 0) +
     (if hitN g row r ∧ axisN row = 2 then 2^144 else 0)) := by
  by_cases a : hitN g row r
  · have e : axisN row = 0 ∨ axisN row = 1 ∨ axisN row = 2 := by omega
    rcases e with e|e|e <;> simp [termN,stamp,a,e,add_comm]
  simp [termN,a]

theorem term_total {v : VP} (g : QBGrid) (a : RowsOK v) (r : ℕ) :
    (∑ i ∈ range v.nn, termN g (nodeR v i) r) = rowSum g v r := by
  rw [sum_congr rfl (fun i hi => term_split (g:=g) (r:=r) (a.2 i (mem_range.mp hi)))]
  simp only [rowSum,money,countN,nodesOn,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]

theorem sigma_pack {v : VP} {g : QBGrid} (a : GeoColumns g) (b : RowsOK v) :
    sigma (fun i => multiTerm g (atN v.nc 352 i)) v.nn = pack 168 g.g.n (rowSum g v) := by
  change sigma (fun i => multiTerm g (nodeR v i)) v.nn = _
  rw [sigma_range,sum_congr rfl (fun i hi => term_eqn a (b.2 i (mem_range.mp hi)))]
  simp only [pack]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => by rw [← mul_sum,term_total g b])

theorem small_money {v : VP} {g : QBGrid} (a : GeoColumns g) (b : RowsOK v) {r : ℕ}
    (j : r<g.g.n) : money g v r < 2^107 := by
  have t : money g v r ≤ ∑ _i ∈ range v.nn, 2^99 := by
    refine sum_le_sum (fun i hi => ?_)
    split
    · exact (charge_small a _ (b.2 i (mem_range.mp hi)) j).le
    exact Nat.zero_le _
  rw [sum_const,card_range,smul_eq_mul] at t
  exact lt_of_le_of_lt (t.trans (Nat.mul_le_mul_right _ b.1)) (by decide)

theorem nodes_card (g : QBGrid) {v : VP} (b : RowsOK v) (r k : ℕ) :
    (nodesOn g v r k).card ≤ 255 :=
  le_trans (card_filter_le _ _) (by rw [card_range];exact b.1)

theorem fit_sum {v : VP} {g : QBGrid} (a : GeoColumns g) (b : RowsOK v) :
    Fits 168 g.g.n (rowSum g v) := by
  intro i hi
  unfold rowSum countN
  have m := small_money a b hi
  have u := nodes_card g b i 0
  have t := nodes_card g b i 1
  have y := nodes_card g b i 2
  omega

end
end T31.One.Lane
