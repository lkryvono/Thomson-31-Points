module
public import T31.LaneCharge

@[expose] public section

/-! Local polynomial extensions suffice for an entire line. Values of
the two extensions at the knot are fixed by the same fee vector. Only
one-sided continuity at the outer endpoints is required. -/
namespace T31.One.Lane.Form
open T31.Face Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 850000

def billLine (A : ℝ → Fees ℝ) (b c : Fees ℝ) (i j k : ℕ) (u v : ℝ) (r : ℝ) :=
  bill (A r) b c i j k r u v

def charge (p : Fees Jet) (b c : Fees ℝ) (i j k : ℕ) (r u v : ℝ) :=
  ownCharge p r u v + otherCharge b c r u v +
  (angleJ (measuredP i) (measuredP j) (measuredP k) u v).dd r + heightCharge p b c r u v

structure LocalData (A : ℝ → Fees ℝ) (b c : Fees ℝ) (i j k : ℕ)
    (u v l h C : ℝ) (s : Finset ℝ) (J : ℝ → ℝ) : Prop where
  width : l < h
  endpoints : ∀ t : ℝ, t=0 ∨ t=1 →
    ContinuousWithinAt (fun x => billLine A b c i j k u v (mixR x l h)) (Icc 0 1) t
  tri : ∀ x ∈ Ioo (0:ℝ) 1, Triangle (mixR x l h) u v
  knots : ∀ x ∈ s, x ∈ Ioo (0:ℝ) 1
  nonneg : ∀ x ∈ s, 0 ≤ J x
  spans : ∀ x ∈ Ioo (0:ℝ) 1, x ∉ s → ∃ p : Fees Jet, charge p b c i j k (mixR x l h) u v ≤ C ∧
    ∀ᶠ t in 𝓝 x, Regular p (mixR t l h) ∧ A (mixR t l h) = sample p (mixR t l h)
  breaks : ∀ x ∈ s, ∃ p q : Fees Jet,
    Regular p (mixR x l h) ∧ Regular q (mixR x l h) ∧
    A (mixR x l h) = sample p (mixR x l h) ∧ A (mixR x l h) = sample q (mixR x l h) ∧
    (∀ᶠ t in 𝓝[<] x, A (mixR t l h) = sample p (mixR t l h)) ∧
    (∀ᶠ t in 𝓝[>] x, A (mixR t l h) = sample q (mixR t l h)) ∧
    changeRate p q (mixR x l h) u v ≤ J x

variable {A : ℝ → Fees ℝ} {b c : Fees ℝ} {i j k : ℕ}
    {u v l h C : ℝ} {s : Finset ℝ} {J : ℝ → ℝ}

theorem LocalData.paid {a jmp : ℝ}
    (d : LocalData A b c i j k u v l h C s J)
    (curve : scale*(h-l)^2*C/2 ≤ a)
    (cost : (∑ x ∈ s, scale*(h-l)*J x*x*(1-x)) ≤ jmp) :
    payF (billLine A b c i j k u v) l h a jmp := by
  let f := fun t => billLine A b c i j k u v (mixR t l h)
  let V := fun p => combined p b c i j k u v
  have E (p : Fees Jet) (t : ℝ) (e : A (mixR t l h) = sample p (mixR t l h)) :
      f t = (V p).v (mixR t l h) := by
    unfold f billLine V
    rw [combined_value,e]
  have cont {p : Fees Jet} {x : ℝ} (g : Regular p (mixR x l h)) (t : x ∈ Ioo (0:ℝ) 1) :
      ContinuousAt (fun z => (V p).v (mixR z l h)) x :=
    (((combined_at b c i j k g (d.tri x t)).1.comp x (span_at l h x).1)).continuousAt
  refine ⟨C,s,J,⟨d.width,?_,d.knots,d.nonneg,?_,?_,cost⟩,curve⟩
  · intro x hx
    by_cases edge : x=0 ∨ x=1
    · exact d.endpoints x edge
    have t : x ∈ Ioo (0:ℝ) 1 :=
      ⟨lt_of_le_of_ne hx.1 (Ne.symm (not_or.mp edge).1),lt_of_le_of_ne hx.2 (not_or.mp edge).2⟩
    suffices c0 : ContinuousAt f x from c0.continuousWithinAt
    by_cases knot : x ∈ s
    · obtain ⟨p,q,hp,hq,ep,eq,a1,a2,_⟩ := d.breaks x knot
      rw [continuousAt_iff_continuous_left'_right']
      exact ⟨(cont hp t).continuousWithinAt.congr_of_eventuallyEq
        (a1.mono fun z ez => E p z ez) (E p x ep),
        (cont hq t).continuousWithinAt.congr_of_eventuallyEq
        (a2.mono fun z ez => E q z ez) (E q x eq)⟩
    obtain ⟨p,_,near⟩ := d.spans x t knot
    exact (cont near.self_of_nhds.1 t).congr
      (near.mono fun z ez => (E p z ez.2).symm)
  · intro x t h0
    obtain ⟨p,kp,near⟩ := d.spans x t h0
    refine ⟨V p,?_,?_⟩
    · unfold V
      rw [combined_dd]
      exact kp
    filter_upwards [near,Ioo_mem_nhds t.1 t.2] with z hz tz
    exact ⟨combined_at _ _ _ _ _ hz.1 (d.tri z tz),E p z hz.2⟩
  · intro x hx
    obtain ⟨p,q,hp,hq,ep,eq,a1,a2,bound⟩ := d.breaks x hx
    have t := d.tri x (d.knots _ hx)
    refine ⟨V p,V q,combined_at _ _ _ _ _ hp t,combined_at _ _ _ _ _ hq t,E p _ ep,E q _ eq,
      a1.mono fun z h => E p z h,a2.mono fun z h => E q z h,?_⟩
    unfold V
    rw [combined_jump _ _ _ _ _ _ _ _ _ _ (ep.symm.trans eq)]
    exact bound
end
end T31.One.Lane.Form

-- The local theorem audit includes private lemmas.
