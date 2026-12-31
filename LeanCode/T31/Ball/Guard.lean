module
public import T31.Ball.Sound
public import T31.OrbitValues

@[expose] public section

/-! P25. A common labelled guard for direct window inclusions at scale 10^11.
Bounds on the dual chords (including nonedges) are supplied by the hull proof.
The chart maps a dual label to a reference label. -/
namespace T31.Ball
open Finset
open scoped RealInnerProductSpace
set_option Elab.async false
set_option maxHeartbeats 1000000
abbrev I := Fin 31
structure Windows where
  lo : I → I → ℕ
  hi : I → I → ℕ
structure Labels where
  p : I → I
  inv : I → I

def Labels.valid (l : Labels) : Bool :=
  (List.finRange 31).all fun i => l.p (l.inv i) == i && l.inv (l.p i) == i
def Labels.perm (l : Labels) (ok : l.valid = true) : Equiv.Perm I where
  toFun := l.p
  invFun := l.inv
  left_inv := by
    simp [Labels.valid,List.all_eq_true] at ok
    exact fun i => (ok i).2
  right_inv := by
    simp [Labels.valid,List.all_eq_true] at ok
    exact fun i => (ok i).1

def checkGuard (A W : Windows) (l : Labels) (t v : ℕ) : Bool :=
  l.valid && (t ≤ v && v ≤ 325745000000) &&
    (List.finRange 31).all fun i => (List.finRange 31).all fun j =>
      (!(i < j)) || (W.lo i j ≤ A.lo (l.inv i) (l.inv j) &&
                   A.hi (l.inv i) (l.inv j) ≤ W.hi i j)

noncomputable section
def Contains (A : Windows) (Y : Config 31) : Prop :=
  ∀ i j, i ≠ j → (A.lo i j : ℝ) / 10^11 ≤ chord Y i j ∧ chord Y i j ≤ (A.hi i j : ℝ) / 10^11

def Matches (b : Data 31) (W : Windows) (v : ℕ) : Prop :=
  b.T = (v : ℝ) / 10^11 ∧ ∀ i j, i < j →
    b.lo i j = (W.lo i j : ℝ) / 10^11 ∧ b.hi i j = (W.hi i j : ℝ) / 10^11

def roundedGram (p : I → I) (Y : Config 31) : ℝ :=
  pairSum fun i j => (⟪Y i, Y j⟫ - (Orbit.gramInt (p i) (p j) : ℝ)/10^11)^2

theorem rounded_nonneg (p : I → I) (Y : Config 31) : 0 ≤ roundedGram p Y := by
  unfold roundedGram pairSum
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  split <;> first | exact sq_nonneg _ | exact le_rfl

theorem pair_const (a : ℝ) : pairSum (n := 31) (fun _ _ => a) = 465 * a := by
  have h := pairSum_two (n := 31) (f := fun _ _ => a) (fun _ _ => rfl)
  have f (i : I) : (∑ j, if i ≠ j then a else 0) = 30*a := by
    rw [← sum_filter]
    have s : univ.filter (fun j => i ≠ j) = univ.erase i := by ext j; simp [ne_comm]
    rw [s,sum_const,card_erase_of_mem (mem_univ i)]
    simp
  simp only [f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  linarith

theorem round_pair {a x k : ℝ} (h : |10^11*x-k| < 1) :
    (a-x)^2 ≤ (1+12/10^11)*(a-k/10^11)^2 + (1+10^11/12)/(10^11)^2 := by
  have e := pow_le_pow_left₀ (abs_nonneg _) h.le 2
  rw [sq_abs] at e
  nlinarith only [e,sq_nonneg (12*(a-k/10^11)+(10^11*x-k))]

theorem gram_round {d : Thomson31.Parameters} (hd : Thomson31.IsReference d)
    (p : Equiv.Perm I) (Y : Config 31) {t : ℕ} (ht : t ≤ 325745000000)
    (h : roundedGram p Y ≤ ((t : ℝ)-80)/10^11) :
    gram (Thomson31.X d ∘ p) Y ≤ (t : ℝ)/10^11 := by
  have a : gram (Thomson31.X d ∘ p) Y ≤ pairSum (fun i j =>
      (1+12/10^11)*(⟪Y i,Y j⟫-(Orbit.gramInt (p i) (p j) : ℝ)/10^11)^2 + (1+10^11/12)/(10^11)^2) :=
    pairSum_le (f := fun i j => (⟪Y i,Y j⟫ - ⟪Thomson31.X d (p i),Thomson31.X d (p j)⟫)^2)
      fun i j hij => round_pair (Orbit.gram_close hd _ _ (p.injective.ne hij.ne))
  rw [pairSum_add, pairSum_mul, pair_const] at a
  unfold roundedGram at h
  have ht' : (t : ℝ) ≤ 325745000000 := by exact_mod_cast ht
  linarith only [a,h,ht']

theorem public_energy (Y : Config 31) : energy Y = Thomson31.E Y := by
  simp only [energy,pairSum,Thomson31.E,Finset.sum_filter,one_div]

theorem guard_sound {d : Thomson31.Parameters} (hd : Thomson31.IsReference d)
    {A W : Windows} {l : Labels} {b : Data 31} {t v : ℕ}
    (matchW : Matches b W v) (ok : checkGuard A W l t v = true)
    {Y : Config 31} (hb : Contains A Y)
    (h : roundedGram l.p Y ≤ ((t : ℝ)-80)/10^11) :
    ∃ p : Equiv.Perm I, (p : I → I) = l.p ∧ InWindows b (Y ∘ p.symm) ∧
      gram (Thomson31.X d) (Y ∘ p.symm) ≤ b.T := by
  simp only [checkGuard,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,forall_const,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at ok
  obtain ⟨⟨hl,ht,hv⟩,inc⟩ := ok
  let p := l.perm hl
  refine ⟨p,rfl,?_,?_⟩
  · intro i j hij
    obtain ⟨u,w⟩ := (inc i j).resolve_left (not_not.mpr hij)
    obtain ⟨a,c⟩ := hb (l.inv i) (l.inv j) (p.symm.injective.ne hij.ne)
    rw [(matchW.2 i j hij).1,(matchW.2 i j hij).2]
    exact ⟨(div_le_div_of_nonneg_right (Nat.cast_le.mpr u) (by positivity)).trans a,
      c.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr w) (by positivity))⟩
  · have g := gram_round hd p Y (ht.trans hv) h
    have e := gram_perm (Thomson31.X d ∘ p) Y p.symm
    rw [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at e
    rw [e,matchW.1]
    exact g.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity))

theorem guarded_exterior {d : Thomson31.Parameters} (hd : Thomson31.IsReference d)
    {A W : Windows} {l : Labels} {b : Data 31} {t v : ℕ}
    (c : Certificate (Thomson31.X d) b) (matchW : Matches b W v) (ok : checkGuard A W l t v = true)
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
end T31.Ball
