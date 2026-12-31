module
public import T31.DiskMetric
public import T31.Star

@[expose] public section

/-! Edges from a vertex in the open cone of a triangular cycle cannot
leave the closed cone. A limiting intersection at a vertex is included. -/
namespace T31.Disk
open CaseGeometry Finset
open scoped RealInnerProductSpace
noncomputable section

def Inside (Y : Config) (i j k v : Label) : Prop :=
  v ∉ ({i,j,k} : Finset Label) ∧ ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    Y v = a • Y i + b • Y j + c • Y k

variable {Y : Config} (A : Faceted Y) {i j k v w : Label}

private theorem forbid_one (hy : admissible Y) (cap : Cap Y 0.845)
    (e : A.Edge v w) (vi : v ≠ i) (wi : w ≠ i)
    {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) :
    t • Y v + Y w ≠ x • Y i := by
  intro eq
  rcases ht.eq_or_lt with h|h
  · rw [← h,zero_smul,zero_add] at eq
    have := congrArg norm eq
    rw [norm_smul,hy.2,hy.2,Real.norm_eq_abs,abs_of_pos hx,mul_one] at this
    rw [← this,one_smul] at eq
    exact wi (hy.1 eq)
  · apply A.not_edge_cone hy (by norm_num) cap e vi.symm wi.symm (mul_pos (inv_pos.mpr hx) h) (inv_pos.mpr hx)
    rw [mul_smul, ← smul_add,eq,inv_smul_smul₀ hx.ne']

private theorem forbid_two (hy : admissible Y) (cap : Cap Y 0.845)
    (e : A.Edge v w) (f : A.Edge i j) (vi : v ≠ i) (vj : v ≠ j) (wi : w ≠ i) (wj : w ≠ j)
    {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hyy : 0 ≤ y) :
    t • Y v + Y w ≠ x • Y i + y • Y j := by
  intro eq
  rcases hx.eq_or_lt with h|p
  · rw [← h,zero_smul,zero_add] at eq
    rcases hyy.eq_or_lt with h|q
    · rw [← h,zero_smul] at eq
      have z := congrArg (fun z : V => ⟪Y w,z⟫) eq
      simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
        hy.2,inner_zero_right,real_inner_comm (Y v) (Y w)] at z
      nlinarith only [z,mul_nonneg ht (A.edge_positive hy cap e).le]
    exact forbid_one A hy cap e vj wj ht q eq
  rcases hyy.eq_or_lt with h|q
  · rw [← h,zero_smul,add_zero] at eq
    exact forbid_one A hy cap e vi wi ht p eq
  rcases ht.eq_or_lt with h|r
  · rw [← h,zero_smul,zero_add] at eq
    exact A.not_edge_cone hy (by norm_num) cap f wi wj p q eq
  exact A.no_crossing_edges hy (by norm_num) cap e f vi vj wi wj r zero_lt_one p q
    (by rw [one_smul];exact eq)

theorem stays (hy : admissible Y) (cap : Cap Y 0.845) (cy : triangle A.mask i j k)
    (inside : Inside Y i j k v) (e : A.Edge v w) (out : w ∉ ({i,j,k} : Finset Label)) :
    Inside Y i j k w := by
  refine ⟨out,?_⟩
  obtain ⟨off,a,b,c,ha,hb,hc,ev⟩ := inside
  simp only [mem_insert,mem_singleton,not_or] at off out
  obtain ⟨vi,vj,vk⟩ := off
  obtain ⟨wi,wj,wk⟩ := out
  let d := sideMap (Y i) (Y j) (Y k)
  let x := sideMap (Y w) (Y j) (Y k)/d
  let y := sideMap (Y i) (Y w) (Y k)/d
  let z := sideMap (Y i) (Y j) (Y w)/d
  have ew : Y w = x • Y i + y • Y j + z • Y k :=
    basis_expand _ _ _ _ (A.clique_side_nonzero hy cap cy)
  let t := max (-x/a) (max (-y/b) (-z/c))
  rcases lt_or_ge t 0 with neg|pos
  · simp only [t,max_lt_iff,div_neg_iff] at neg
    exact ⟨x,y,z,by rcases neg.1 with h|h <;> linarith,
      by rcases neg.2.1 with h|h <;> linarith,by rcases neg.2.2 with h|h <;> linarith,ew⟩
  have mx : -x/a ≤ t := le_max_left .. 
  have my : -y/b ≤ t := (le_max_left ..).trans (le_max_right ..)
  have mz : -z/c ≤ t := (le_max_right ..).trans (le_max_right ..)
  have px : 0 ≤ t*a+x := by linarith only [(div_le_iff₀ ha).mp mx]
  have py : 0 ≤ t*b+y := by linarith only [(div_le_iff₀ hb).mp my]
  have pz : 0 ≤ t*c+z := by linarith only [(div_le_iff₀ hc).mp mz]
  have eq : t • Y v + Y w = (t*a+x) • Y i + (t*b+y) • Y j + (t*c+z) • Y k := by
    rw [ev,ew];simp only [smul_add,smul_smul,add_smul];abel
  have hit : t = -x/a ∨ t = -y/b ∨ t = -z/c := by
    unfold t;rcases max_choice (-x/a) (max (-y/b) (-z/c)) with h|h
    · exact .inl h
    · rw [h];exact .inr (max_choice ..)
  exfalso
  rcases hit with h|h|h
  · rw [show t*a+x = 0 by rw [h,div_mul_cancel₀ _ ha.ne'];ring,zero_smul,zero_add] at eq
    exact forbid_two A hy cap e cy.2.2.2.2.1 vj vk wj wk pos py pz eq
  · rw [show t*b+y = 0 by rw [h,div_mul_cancel₀ _ hb.ne'];ring,zero_smul,add_zero,add_comm
      ((t*a+x) • Y i)] at eq
    exact forbid_two A hy cap e cy.2.2.2.2.2 vk vi wk wi pos pz px eq
  · rw [show t*c+z = 0 by rw [h,div_mul_cancel₀ _ hc.ne'];ring,zero_smul,add_zero] at eq
    exact forbid_two A hy cap e cy.2.2.2.1 vi vj wi wj pos px py eq

end
end T31.Disk

-- The local theorem audit includes private lemmas.
