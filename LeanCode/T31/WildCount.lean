module
public import T31.WildRoom

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild.Settle
open CaseGeometry Face P16 Finset Rims Lanes FP
noncomputable section
variable {T : Target} {t : Tables31} {r : Rates} {l m : ℕ → ℕ} {e : P.Entry}

def bucket (l m : ℕ → ℕ) (j : ℕ) := if l j=0 then 6 else m j
def resolve (g i : ℕ) := if i=6 then if g<2 then 2 else 3 else i
def actual (T : Target) (l m : ℕ → ℕ) (j : ℕ) :=
  resolve (T.deg j-4) (bucket l m j)

theorem bucketSpec (lab : ∀ j, j<31 → Label (T.deg j) (l j) (m j))
    {j : ℕ} (hj : j<31) : bucket l m j<7 ∧ actual T l m j<6 ∧
    allows (m j) (actual T l m j) ∧ m j ≤ 6 := by
  have a := lab j hj
  unfold Label at a
  unfold allows actual resolve bucket
  split_ifs at * <;> omega

theorem tally (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length = ∑ j ∈ range n, if p j then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih,sum_range_succ]
    cases h:p n <;> simp [h]

theorem counts (q : Quotas T t) {g : ℕ} (hg : g<5) :
    classCount t (g+4) = ∑ j ∈ range 31, if (T.deg j-4)=g then 1 else 0 := by
  rw [← q.total _ (by omega) (by omega),basket,tally]
  apply sum_congr rfl
  intro j hj
  have := T.degrees _ (mem_range.mp hj)
  simp only [beq_iff_eq];split_ifs <;> omega

theorem counted (q : Quotas T t) (lab : ∀ j, j<31 → Label (T.deg j) (l j) (m j))
    {g i : ℕ} (hg : g<5) :
    units t l m g i = ∑ j ∈ range 31, if T.deg j-4=g then
      if bucket l m j=i then 1 else 0 else 0 := by
  unfold units
  split
  next hi =>
    rw [counts q hg,tally]
    have h : (∑ j ∈ range 31, if (l j == g+4) then 1 else 0) +
        (∑ j ∈ range 31, if T.deg j-4=g then if bucket l m j=i then 1 else 0 else 0) =
        ∑ j ∈ range 31, if T.deg j-4=g then 1 else 0 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have a := lab j (mem_range.mp hj)
      have := T.degrees j (mem_range.mp hj)
      unfold Label at a
      simp only [bucket,beq_iff_eq]
      split_ifs at * <;> omega
    omega
  next hi =>
    rw [tally]
    apply sum_congr rfl
    intro j hj
    have := T.degrees j (mem_range.mp hj)
    have a := lab j (mem_range.mp hj)
    unfold Label at a
    simp only [bucket,Bool.and_eq_true,beq_iff_eq]
    split_ifs at * <;> omega

theorem aggr (f : ℕ → ℕ) (n : ℕ) :
    accumulate f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate,ih,sum_range_succ]

theorem seven (f : ℕ → ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range (7*n), f (j/7) (j%7)) = ∑ g ∈ range n, ∑ i ∈ range 7, f g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ _ n]
    congr 1
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [show (7*n+j)/7=n by omega,show (7*n+j)%7=j by omega]

theorem collective (r : Rates) (q : Quotas T t) (lab : ∀ j, j<31 → Label (T.deg j) (l j) (m j)) :
    correction t r l m =
      ∑ j ∈ range 31, price r (T.deg j-4) (actual T l m j) := by
  rw [correction,aggr,show 35=7*5 by decide,seven (fun g i => units t l m g i * price r g i)]
  let v (g i j : ℕ) := (if T.deg j-4=g then if bucket l m j=i then 1 else 0 else 0) * price r g i
  have st : (∑ g ∈ range 5, ∑ i ∈ range 7, units t l m g i * price r g i) =
      ∑ g ∈ range 5, ∑ i ∈ range 7, ∑ j ∈ range 31, v g i j := by
    refine sum_congr rfl fun g hg => sum_congr rfl fun i _ => ?_
    rw [counted q lab (mem_range.mp hg),sum_mul]
  rw [st]
  simp_rw [show ∀ g, (∑ i ∈ range 7, ∑ j ∈ range 31, v g i j) =
    ∑ j ∈ range 31, ∑ i ∈ range 7, v g i j from fun _ => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hd := T.degrees j (mem_range.mp hj)
  have hl := (bucketSpec lab (mem_range.mp hj)).1
  have dg : T.deg j-4 < 5 := by omega
  simp [v,ite_mul,dg,hl]
  unfold actual resolve price
  split_ifs <;> omega

theorem expenses (q : Quotas T t) :
    (∑ g ∈ range 5, (classCount t (g+4):ℤ)*(2522469000-G g)) =
      ∑ j ∈ range 31, (2522469000-G (T.deg j-4)) := by
  have a (g) (hg : g ∈ range 5) : (classCount t (g+4):ℤ)*(2522469000-G g) =
      ∑ j ∈ range 31, (if T.deg j-4=g then (1:ℤ) else 0)*(2522469000-G g) := by
    rw [counts q (mem_range.mp hg)]
    push_cast
    rw [sum_mul]
  rw [sum_congr rfl a,sum_comm]
  apply sum_congr rfl
  intro j hj
  have hd := T.degrees j (mem_range.mp hj)
  have dg : T.deg j-4 < 5 := by omega
  simp [ite_mul,dg]

theorem budget (pay : Pay t r e) (q : Quotas T t) (lab : ∀ j, j<31 → Label (T.deg j) (l j) (m j)) :
    1000*((correction t r l m:ℤ)-r.base) ≤
    ∑ j ∈ range 31, income Fold31.sample (T.deg j) (actual T l m j) := by
  have a := pay.root
  rw [expenses q] at a
  rw [collective r q lab,mul_sub]
  push_cast
  apply le_trans (sub_le_sub_left a _)
  rw [mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  have hd := T.degrees j (mem_range.mp hj)
  have u := pay.rate (T.deg j-4) (by omega) _ (bucketSpec lab (mem_range.mp hj)).2.1
  rw [show ((T.deg j-4:ℕ):ℤ)+4=T.deg j by omega] at u
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  exact u

end
end T31.Search.Packed.Wild.Settle
