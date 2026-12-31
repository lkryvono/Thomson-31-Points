module
public import T31.R6.Surface
public import T31.Bill13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open CaseGeometry Finset Search.P
noncomputable section

/-- Ceiling the budget, flooring the full fees, taking minima on partial
words and rounding down after normalization are in this order. -/
theorem subset_bill {u : ℕ → ℕ} {B : ℕ} (full : (∑ i ∈ range 31, u i) ≤ B) (pos : 0<B)
    {cs : List ℕ} (nd : cs.Nodup) (bound : ∀ c ∈ cs, c<31)
    {f : ℕ → ℕ} (pay : ∀ c ∈ cs, B*f c ≤ 10000000*u c) : (cs.map f).sum ≤ 10000000 := by
  have t : cs.toFinset ⊆ range 31 := by
    intro i hi
    exact mem_range.mpr (bound _ (List.mem_toFinset.mp hi))
  apply le_of_mul_le_mul_left _ pos
  rw [← List.sum_toFinset _ nd]
  have z : (∑ i ∈ cs.toFinset, B*f i) ≤ ∑ i ∈ cs.toFinset, 10000000*u i :=
    sum_le_sum (fun i hi => pay i (List.mem_toFinset.mp hi))
  rw [← mul_sum,← mul_sum] at z
  exact z.trans ((Nat.mul_le_mul_left _ ((sum_le_sum_of_subset t).trans full)).trans (mul_comm ..).le)

structure LaneBudget (allows : PartialKey) (price : Entry) (lane : ℕ) where
  B : ℕ
  order : Fin 31 ≃ Label
  p : Label → ℕ
  pos : 0<B
  dom : ∀ i : Fin 31, ∀ q v, allows lane i.val q → price q v →
    B*v ≤ 10000000*p (order i)

theorem LaneBudget.lane_le {allows : PartialKey} {price : Entry} {lane : ℕ}
    (l : LaneBudget allows price lane) (h : ∑ i, l.p i ≤ l.B)
    (cs : List ℕ) (nd : cs.Nodup) (b : ∀ i ∈ cs, i<31) (q f : ℕ → ℕ)
    (z : ∀ i ∈ cs, allows lane i (q i) ∧ price (q i) (f i)) :
    (cs.map f).sum ≤ 10000000 := by
  let u := fun i : ℕ => if e : i<31 then l.p (l.order ⟨i,e⟩) else 0
  have w : (∑ i ∈ range 31, u i) ≤ l.B := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [u] using (l.order.sum_comp l.p).le.trans h
  apply subset_bill w l.pos nd b
  intro i hi
  rw [show u i = l.p (l.order ⟨i,b i hi⟩) by simp [u,b i hi]]
  exact l.dom ⟨i,b i hi⟩ _ _ (z i hi).1 (z i hi).2

def payable (p : Label → ℕ) (low cost : Label → ℝ) :=
  ∀ i, 10*(p i:ℝ)+low i ≤ cost i

theorem budget {p : Label → ℕ} {low cost : Label → ℝ} {base upper : ℝ} {B : ℕ}
    (full : payable p low cost) (bound : base + ∑ i, cost i ≤ upper)
    (rounded : upper ≤ base + (∑ i, low i) + 10*(B:ℝ)) :
    ∑ i, p i ≤ B := by
  have t := sum_le_sum (s:=univ) (fun i _ => full i)
  rw [sum_add_distrib,← mul_sum] at t
  have y : ∑ i, (p i:ℝ) ≤ (B:ℝ) := by linarith only [t,bound,rounded]
  exact_mod_cast y

theorem prices {allows : PartialKey} {price : Entry}
    (h : ∀ lane, lane < 4 → ∃ l : LaneBudget allows price lane, ∑ i, l.p i ≤ l.B) :
    PriceOK allows price := by
  intro lane hl
  obtain ⟨l,e⟩ := h lane hl
  exact l.lane_le e
end
end T31.Words
