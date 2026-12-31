module
public import T31.R5.Semantic
public import T31.R5.P4
public import T31.Ball.Frame

@[expose] public section

/-! P24 from the packed, gauged certificate. P25 uses the same window and receipt
checks as the comparison with an explicit list of residual monomials. -/
namespace T31.Ball.Cert
open Finset CAP.BallPSD
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Inputs (T : Table) (D : Dat) (a : Spec) (P : Params) (cols : ℕ) : Prop where
  dat : D.Ok
  dim : P.n = 279
  bits : D.W = ⟨P.w,P.a⟩
  mixed : ∀ i j : Fin 31, i < j → mixOk D i j = true
  point : ∀ i : Fin 31, oneOk D i = true
  psd : check P D.rows cols = true
  charts : (List.range 94).all (rowOK T D) = true
  labels : binds T D a.W = true
  g : T.g ≤ 1073741824
  rad : T.radius ≤ 1/3
  ball : T.radius * 2^16 ≤ D.R2
  la : 500 ≤ D.la
  small : 12*(a.v/(10:ℝ)^11) < (103129/10000)^2
  limit : a.v/(10:ℝ)^11 ≤ (103129/10000)*T.radius - 5*T.radius^2/12

structure Verified {n : ℕ} (X : Config n) (b : Data n) : Prop where
  frame : FrameLower X b.α
  radius : 0 ≤ b.R2 ∧ b.R2 ≤ 1 ∧ b.R2 < b.α
  small : 12*b.T < b.α^2
  limit : b.T ≤ b.α*b.R2 - 5*b.R2^2/12
  slope : -(1/2) < b.γ
  slots : ∀ i j, i < j → SlotOK b.γ b.R2 (b.w i j) (chord X i j) (b.lo i j) (b.hi i j)
  positive : PosOK X b.w b.R2 b.hi

variable {T : Table} {D : Dat} {a : Spec} {P : Params} {cols : ℕ}
    {d : Thomson31.Parameters}
theorem mixed_row {i j : Fin 31}
    (h : (List.range 31).all (fun k => (!(i.val < k)) || mixOk D i k) = true) (ij : i < j) :
    mixOk D i j = true := by
  have e := List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt)
  simpa only [show i.val < j.val from ij, decide_true, Bool.not_true, Bool.false_or] using e

theorem verify (h : Inputs T D a P cols) (hd : Thomson31.IsReference d) :
    Verified (Thomson31.X d) (data T D a) := by
  have h2 := h.rad
  have hv : T.V ≤ 2^84 := by
    unfold Table.radius at h2
    exact_mod_cast (show (T.V:ℝ) ≤ 2^84 by linarith only [h2])
  refine ⟨reference_frame hd,?_,h.small,h.limit,?_,slots_all hd h.labels h.charts h.g hv,?_⟩
  · change 0 ≤ T.radius ∧ T.radius ≤ 1 ∧ T.radius < 103129/10000
    exact ⟨by unfold Table.radius; positivity, by linarith, by linarith⟩
  · change -(1/2:ℝ) < T.g / 1073741824
    linarith [Nat.cast_nonneg (α:=ℝ) T.g]
  exact pos_ok h.dat h.dim h.bits h.mixed h.point h.psd hd.2.1.1 (ref_close hd)
    (hi := (data T D a).hi) (fun i j ij => (binds_sound hd h.labels i j ij).2.2.2.2.2)
    h2 h.ball h.la

section
variable {n : ℕ} {X Y : Config n} {b : Data n}
theorem mass_bound (c : Verified X b) {g t : ℝ} (hg : g ≤ b.T)
    (h1 : t^2/12 ≤ g) (h2 : b.α*t - 5*t^2/12 ≤ g) : t ≤ b.R2 := by
  have h := c.radius.1
  have k := c.radius.2.2
  have ht : t < b.α := by
    by_contra! e
    have m := pow_le_pow_left₀ (h.trans k.le) e 2
    linarith only [m,c.small,hg,h1]
  by_contra! e
  have pos : 0 < 12*b.α-5*(t+b.R2) := by linarith
  linarith only [h2,hg,c.limit,mul_pos (sub_pos.mpr e) pos]

theorem ball_sound (hx : admissible X) (sx : stationary X) (hy : admissible Y) (sy : stationary Y)
    (le : energy Y ≤ energy X) (c : Verified X b) (w : InWindows b Y) (hg : gram X Y ≤ b.T) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, Q ∘ Y = X := by
  obtain ⟨Q,g,h1,h2⟩ := gram_aligned hx.2 c.frame hy.2
  have hr := mass_bound c hg h1 h2
  have nn : 0 ≤ mass (Q ∘ Y - X) := sum_nonneg fun _ _ => sq_nonneg _
  rcases nn.eq_or_lt with h | hp
  · refine ⟨Q, funext fun i => ?_⟩
    have e := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h.symm i (mem_univ i)
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (two_ne_zero)).mp e))
  have ha : admissible (Q ∘ Y) :=
    ⟨Q.injective.comp hy.1,fun i => by rw [Function.comp_apply,Q.norm_map,hy.2]⟩
  have bad := duel hx ha sx (stationary_map sy Q) g c.slope hr hp b.w (lo := b.lo) (hi := b.hi)
    (fun i j h => by rw [chord_map]; exact ⟨(w i j h).1,(w i j h).2,c.slots i j h⟩) c.positive
  exact False.elim (bad.not_ge ((energy_map Y Q).le.trans le))

end

def Family (a : Spec) : Prop :=
  ∀ {d : Thomson31.Parameters}, Thomson31.IsReference d →
    ∃ b : Data 31, Verified (Thomson31.X d) b ∧ Matches b a.W a.v

theorem family (h : Inputs T D a P cols) : Family a := by
  exact fun {_} hd => ⟨data T D a, verify h hd, rfl, fun _ _ _ => ⟨rfl,rfl⟩⟩

theorem exterior (h : Family a) (hd : Thomson31.IsReference d)
    {Y : Config 31} (hy : Thomson31.IsConfiguration Y) (sy : Thomson31.Stationary Y)
    (le : Thomson31.E Y ≤ Thomson31.E (Thomson31.X d))
    (hw : ∀ i j, i < j → a.W.lo i j/(10:ℝ)^11 ≤ chord Y i j ∧ chord Y i j ≤ a.W.hi i j/(10:ℝ)^11)
    (neq : ¬ Thomson31.Congruent Y (Thomson31.X d)) :
    a.v/(10:ℝ)^11 < gram (Thomson31.X d) Y := by
  obtain ⟨b,c,hb,hb'⟩ := h hd
  by_contra! h
  have win : InWindows b Y := by
    intro i j ij
    rw [(hb' i j ij).1,(hb' i j ij).2]
    exact hw i j ij
  rw [← public_energy,← public_energy] at le
  rw [← hb] at h
  obtain ⟨Q,hQ⟩ := ball_sound ⟨hd.2.1.2,hd.2.1.1⟩ hd.2.2 ⟨hy.2,hy.1⟩ sy le c win h
  apply neq
  refine ⟨Q.symm,Equiv.refl _,fun i => ?_⟩
  change Y i = Q.symm (Thomson31.X d i)
  rw [← congrFun hQ i, Function.comp_apply,Q.symm_apply_apply]

theorem guarded_exterior {d : Thomson31.Parameters} (hd : Thomson31.IsReference d)
    {A W : Windows} {l : Labels} {b : Data 31} {t v : ℕ}
    (c : Verified (Thomson31.X d) b) (matchW : Matches b W v) (ok : checkGuard A W l t v = true)
    {Y : Config 31} (hy : Thomson31.IsConfiguration Y) (sy : Thomson31.Stationary Y)
    (le : Thomson31.E Y ≤ Thomson31.E (Thomson31.X d)) (hb : Contains A Y)
    (neq : ¬ Thomson31.Congruent Y (Thomson31.X d)) :
    ((t : ℝ)-80)/10^11 < roundedGram l.p Y := by
  by_contra! h
  obtain ⟨p,_,win,g⟩ := guard_sound hd matchW ok hb h
  have le' : energy (Y ∘ p.symm) ≤ energy (Thomson31.X d) := by
    rw [energy_perm,public_energy,public_energy]; exact le
  have ha : admissible (Y ∘ p.symm) := ⟨hy.2.comp p.symm.injective, fun _ => hy.1 _⟩
  obtain ⟨Q,hQ⟩ := ball_sound ⟨hd.2.1.2,hd.2.1.1⟩ hd.2.2 ha (stationary_perm sy p.symm) le' c win g
  apply neq
  refine ⟨Q.symm,p,fun i => ?_⟩
  have e := congrFun hQ (p i)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at e
  rw [← e,Q.symm_apply_apply]
end
end T31.Ball.Cert
