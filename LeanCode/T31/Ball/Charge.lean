module
public import T31.Ball.Guard

@[expose] public section

/-! P25 for the entire ball contribution of a receipt. A missing family pays the
whole constant using nonnegativity. A selected family permits threshold weakening. -/
namespace T31.Ball
set_option Elab.async false
set_option maxHeartbeats 600000
structure Spec where
  W : Windows
  v : ℕ
structure Term (J : Type) where
  labels : Labels
  q : ℕ
  t : ℕ
  useFamily : Option J
structure Receipt (J : Type) where
  bounds : Windows
  ts : List (Term J)
  margin : ℕ

variable {J : Type}
def Term.check (a : Term J) (db : J → Spec) (A : Windows) : Bool :=
  match a.useFamily with
  | none => a.labels.valid
  | some i => checkGuard A (db i).W a.labels a.t (db i).v

def Term.debit (a : Term J) : ℕ :=
  match a.useFamily with
  | none => a.q * (a.t - 80)
  | some _ => 0

def checkReceipt (db : J → Spec) (r : Receipt J) : Bool :=
  r.ts.all (fun a => a.check db r.bounds) && (r.ts.map Term.debit).sum < r.margin*10^11

noncomputable section
def Known (db : J → Spec) (d : Thomson31.Parameters) :=
  ∀ i, ∃ (b : Data 31) (Q : V ≃ₗᵢ[ℝ] V), Nonempty (Certificate (Q ∘ Thomson31.X d) b) ∧ Matches b (db i).W (db i).v

def Term.value (a : Term J) (Y : Config 31) :=
  (a.q : ℝ) / 10^11 * (roundedGram a.labels.p Y - ((a.t : ℝ)-80)/10^11)

variable {d : Thomson31.Parameters} {db : J → Spec} {A : Windows} {Y : Config 31}

theorem frame_map {n : ℕ} {X : Config n} {α : ℝ} (Q : V ≃ₗᵢ[ℝ] V)
    (h : FrameLower X α) : FrameLower (Q ∘ X) α := by
  intro v
  have a := h (Q.symm v)
  rw [Q.symm.norm_map] at a
  refine a.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Q.inner_map_map (X i) (Q.symm v), Q.apply_symm_apply]
  rfl

theorem admissible_map {n : ℕ} {X : Config n} (Q : V ≃ₗᵢ[ℝ] V) (h : admissible X) :
    admissible (Q ∘ X) :=
  ⟨Q.injective.comp h.1,fun i => (Q.norm_map _).trans (h.2 i)⟩

/-- An independent orthogonal choice of coordinates for each polynomial certificate. -/
theorem guarded_in_frame (hd : Thomson31.IsReference d) (Q : V ≃ₗᵢ[ℝ] V)
    {W : Windows} {l : Labels} {b : Data 31} {t v : ℕ}
    (c : Certificate (Q ∘ Thomson31.X d) b) (matchW : Matches b W v) (ok : checkGuard A W l t v = true)
    (hy : Thomson31.IsConfiguration Y) (sy : Thomson31.Stationary Y)
    (le : Thomson31.E Y ≤ Thomson31.E (Thomson31.X d)) (hb : Contains A Y)
    (neq : ¬ Thomson31.Congruent Y (Thomson31.X d)) :
    ((t : ℝ)-80)/10^11 < roundedGram l.p Y := by
  by_contra! h
  obtain ⟨p,_,win,g⟩ := guard_sound hd matchW ok hb h
  have le' : energy (Y ∘ p.symm) ≤ energy (Q ∘ Thomson31.X d) := by
    rw [energy_perm,energy_map,public_energy,public_energy]; exact le
  have ha : admissible (Y ∘ p.symm) := ⟨hy.2.comp p.symm.injective, fun _ => hy.1 _⟩
  have ge : gram (Q ∘ Thomson31.X d) (Y ∘ p.symm) ≤ b.T := by
    simpa only [gram,Function.comp_apply,Q.inner_map_map] using g
  obtain ⟨R,hR⟩ := ball_sound (admissible_map Q ⟨hd.2.1.2,hd.2.1.1⟩) (stationary_map hd.2.2 Q)
    ha (stationary_perm sy p.symm) le' c win ge
  apply neq
  refine ⟨Q.trans R.symm,p,fun i => ?_⟩
  have e := congrFun hR (p i)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at e
  change _ = R.symm (Q (Thomson31.X d (p i)))
  rw [← e,R.symm_apply_apply]

theorem term_floor (hd : Thomson31.IsReference d) (hk : Known db d)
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
    obtain ⟨b,Q,⟨c⟩,hm⟩ := hk i
    have hg := guarded_in_frame hd Q c hm ok hy sy le hb neq
    simp only [Nat.cast_zero, neg_zero, zero_div]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hg.le)

theorem sum_floor (ts : List (Term J))
    (h : ∀ a ∈ ts, -(a.debit : ℝ)/(10^11)^2 ≤ a.value Y) :
    -((ts.map Term.debit).sum : ℝ)/(10^11)^2 ≤ (ts.map (·.value Y)).sum := by
  induction ts with
  | nil => simp
  | cons a t ih =>
    have ha := h a List.mem_cons_self
    have hl := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    linarith only [ha,hl]

theorem receipt_sound (hd : Thomson31.IsReference d) (hk : Known db d)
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
end T31.Ball
