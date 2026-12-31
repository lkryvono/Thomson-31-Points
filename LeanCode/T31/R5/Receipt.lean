module
public import T31.R5.Finish

@[expose] public section

namespace T31.Ball.Cert
set_option maxHeartbeats 1500000
noncomputable section
variable {J : Type} {d : Thomson31.Parameters} {db : J → Spec} {A : Windows} {Y : Config 31}

theorem term_floor (hd : Thomson31.IsReference d) (hk : ∀ i, Family (db i))
    (hy : Thomson31.IsConfiguration Y) (sy : Thomson31.Stationary Y)
    (le : Thomson31.E Y ≤ Thomson31.E (Thomson31.X d)) (hb : Contains A Y)
    (neq : ¬ Thomson31.Congruent Y (Thomson31.X d))
    {a : Term J} (ok : a.check db A = true) :
    -(a.debit : ℝ)/(10^11)^2 ≤ a.value Y := by
  unfold Term.check at ok
  unfold Term.value Term.debit
  cases h : a.useFamily with
  | none =>
    have hsub : (a.t : ℝ) - 80 ≤ ((a.t-80 : ℕ) : ℝ) := by
      by_cases ht : 80 ≤ a.t
      · rw [Nat.cast_sub ht]; norm_num
      · have : (a.t : ℝ) < 80 := by exact_mod_cast Nat.lt_of_not_ge ht
        linarith [Nat.cast_nonneg (α:=ℝ) (a.t-80)]
    simp only [Nat.cast_mul]
    have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) a.q) (rounded_nonneg a.labels.p Y)
    have hq := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg (α:=ℝ) a.q)
    linarith only [hn,hq]
  | some i =>
    rw [h] at ok
    obtain ⟨b,c,hm⟩ := hk i hd
    have hg := guarded_exterior hd c hm ok hy sy le hb neq
    simp only [Nat.cast_zero, neg_zero, zero_div]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hg.le)

theorem receipt_sound (hd : Thomson31.IsReference d) (hk : ∀ i, Family (db i))
    (r : Receipt J) (ok : checkReceipt db r = true)
    (hy : Thomson31.IsConfiguration Y) (sy : Thomson31.Stationary Y)
    (le : Thomson31.E Y ≤ Thomson31.E (Thomson31.X d)) (hb : Contains r.bounds Y)
    (lower : (r.margin : ℝ) / 10^11 ≤ Thomson31.E Y - Thomson31.E (Thomson31.X d) -
      (r.ts.map (·.value Y)).sum) : Thomson31.Congruent Y (Thomson31.X d) := by
  by_contra neq
  simp only [checkReceipt,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have a := sum_floor (Y:=Y) r.ts fun t ht => term_floor hd hk hy sy le hb neq (ok.1 t ht)
  have m : ((r.ts.map Term.debit).sum : ℝ) < r.margin*(10:ℝ)^11 := by exact_mod_cast ok.2
  linarith only [a,m,lower,le]
end
end T31.Ball.Cert
