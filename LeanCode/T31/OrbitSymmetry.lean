module
public import T31.OrbitReal

@[expose] public section

/-! The ten force components suffice. A permutation takes any variable
coordinate to its sample. At fixed coordinates in a row the forces are
equal, so tangency determines the remaining component. -/
namespace T31.Orbit.R
open Thomson31 Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem action : ∀ g i k, code (perm g i) k = code i (axes g k) := by decide +kernel
theorem label_perm : ∀ g i j, perm g i = perm g j → i = j := by decide +kernel
theorem axis_perm : ∀ g k l, axes g k = axes g l → k = l := by decide +kernel
theorem sampled : ∀ i k, (∃ a : A, ∃ g, perm g (sample a).1 = i ∧ axes g k = (sample a).2) ∨
    10 ≤ code i k := by decide +kernel
theorem fixed : ∀ i, ∃ k, 10 ≤ code i k := by decide +kernel
theorem swap_fixed : ∀ i k l, 10 ≤ code i k → 10 ≤ code i l →
    ∃ g, perm g i = i ∧ axes g k = l := by decide +kernel

theorem inv_perm (g : Fin 6) (u : K → ℝ) : inv (u ∘ axes g) = inv u := by
  have h : Function.Injective (axes g) := fun _ _ => axis_perm g _ _
  have s := Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h))
    (fun k => u k * u k)
  exact congrArg (fun t : ℝ => (Real.sqrt t)⁻¹) s

theorem raw_perm (d : Parameters) (g : Fin 6) (i : I) (k : K) :
    raw d (perm g i) k = raw d i (axes g k) := by
  rw [raw_apply,raw_apply,action]

theorem x_perm (d : Parameters) (g : Fin 6) (i : I) (k : K) :
    X d (perm g i) k = X d i (axes g k) := by
  have he : ⇑(raw d (perm g i)) = ⇑(raw d i) ∘ axes g := funext (raw_perm d g i)
  change ‖raw d (perm g i)‖⁻¹ * raw d (perm g i) k = ‖raw d i‖⁻¹ * raw d i (axes g k)
  rw [raw_perm,← inv_norm,← inv_norm,he,inv_perm]

theorem row_perm (d : Parameters) (g : Fin 6) (i : I) (k : K) :
    row d (perm g i) k = row d i (axes g k) := by
  have h : Function.Injective (perm g) := fun _ _ => label_perm g _ _
  have a : Function.Injective (axes g) := fun _ _ => axis_perm g _ _
  let e := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h)
  let t := fun j => if perm g i = j then 0 else f d (perm g i) j k
  refine (Equiv.sum_comp e t).symm.trans ?_
  apply sum_congr rfl
  intro j _
  change (if perm g i = perm g j then _ else f _ _ (perm g j) _) = _
  have hp : ip (X d (perm g i)) (X d (perm g j)) = ip (X d i) (X d j) := by
    unfold ip
    simp only [x_perm]
    exact Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp a))
      (fun l => X d i l * X d j l)
  have he : dif (X d (perm g i)) (X d (perm g j)) = dif (X d i) (X d j) ∘ axes g := by
    funext l
    simp only [dif,Function.comp_apply,x_perm]
  simp only [h.eq_iff,f,q_eq,he,inv_perm,hp,x_perm]

theorem complete {d : Parameters} (hd : IsConfiguration (X d)) :
    Stationary (X d) ↔ F d = 0 := by
  rw [stationary_iff]
  constructor
  · intro h
    exact funext fun a => h _ _
  intro h i
  have van (k : K) (hk : ¬ 10 ≤ code i k) : row d i k = 0 := by
    obtain ⟨a,g,hi,hl⟩ := (sampled i k).resolve_right hk
    rw [← hi,row_perm,hl]
    exact congrFun h a
  obtain ⟨l,hl⟩ := fixed i
  have same (k : K) (hk : 10 ≤ code i k) :
      X d i k = X d i l ∧ row d i k = row d i l := by
    obtain ⟨g,hi,he⟩ := swap_fixed i k l hk hl
    have e := x_perm d g i k
    have f := row_perm d g i k
    rw [hi,he] at e f
    exact ⟨e,f⟩
  let S := univ.filter (fun k => 10 ≤ code i k)
  have hs : 0 < S.card := card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  have prod : (S.card : ℝ) * (X d i l * row d i l) = 0 := by
    rw [← nsmul_eq_mul,← sum_const]
    calc
      _ = ∑ k ∈ S, X d i k * row d i k := sum_congr rfl fun k hk => by
        obtain ⟨p,q⟩ := same k (mem_filter.mp hk).2
        rw [p,q]
      _ = ∑ k, X d i k * row d i k :=
        sum_subset (subset_univ _) fun k hk hn => by
          rw [van k (fun he => hn (mem_filter.mpr ⟨hk,he⟩)),mul_zero]
      _ = 0 := row_tangent hd i
  have nx : X d i l ≠ 0 := by
    have hn : raw d i ≠ 0 := by
      intro ez
      have := hd.1 i
      simp [X,ez] at this
    change ‖raw d i‖⁻¹ * raw d i l ≠ 0
    refine mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hn)) ?_
    rw [raw_apply,pick,dif_neg (not_lt.mpr hl)]
    split <;> norm_num
  have zl := (mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (by positivity))).resolve_left nx
  intro k
  by_cases hk : 10 ≤ code i k
  · exact (same k hk).2.trans zl
  · exact van k hk

end
end T31.Orbit.R

-- The local theorem audit includes private lemmas.
