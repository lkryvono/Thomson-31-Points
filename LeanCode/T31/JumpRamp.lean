module
public import T31.JumpCore

@[expose] public section

namespace T31.Jump
open Set Filter Finset
open scoped Topology
noncomputable section

def ramp (b j x : ℝ) := j * max 0 (x-b)
def raises (s : Finset ℝ) (J : ℝ → ℝ) (x : ℝ) := ∑ b ∈ s, ramp b (J b) x

theorem ramp_lo {x b : ℝ} (j : ℝ) (h : x < b) : HasDerivAt (ramp b j) 0 x := by
  apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds h] with z hz
  simp [ramp,max_eq_left (sub_nonpos.mpr (le_of_lt (show z < b from hz)))]

theorem ramp_hi {x b : ℝ} (j : ℝ) (h : b < x) : HasDerivAt (ramp b j) j x := by
  have v : HasDerivAt (fun z : ℝ => j*(z-b)) j x := by
    simpa using (((hasDerivAt_id x).sub_const b).const_mul j)
  apply v.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with z hz
  simp [ramp,max_eq_right (sub_nonneg.mpr (le_of_lt (show b < z from hz)))]

theorem ramp_left (b j x : ℝ) :
    HasDerivWithinAt (ramp b j) (if b < x then j else 0) (Iio x) x := by
  split
  · next h => exact (ramp_hi j h).hasDerivWithinAt
  · next h =>
    apply (hasDerivWithinAt_const x (Iio x) (0:ℝ)).congr
    · intro z hz
      simp [ramp,max_eq_left (sub_nonpos.mpr ((show z < x from hz).le.trans (not_lt.mp h)))]
    · simp [ramp,max_eq_left (sub_nonpos.mpr (not_lt.mp h))]

theorem ramp_right (b j x : ℝ) :
    HasDerivWithinAt (ramp b j) (if b ≤ x then j else 0) (Ioi x) x := by
  split
  · next h =>
    have v : HasDerivAt (fun z : ℝ => j*(z-b)) j x := by
      simpa using (((hasDerivAt_id x).sub_const b).const_mul j)
    apply v.hasDerivWithinAt.congr
    · intro z hz
      simp [ramp,max_eq_right (sub_nonneg.mpr (h.trans (show x < z from hz).le))]
    · simp [ramp,max_eq_right (sub_nonneg.mpr h)]
  · next h => exact (ramp_lo j (not_le.mp h)).hasDerivWithinAt

theorem raises_convex {s : Finset ℝ} {J : ℝ → ℝ} (pos : ∀ b ∈ s, 0 ≤ J b)
    (u v : ℝ) : ConvexOn ℝ (Icc u v) (raises s J) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show raises ∅ J = (fun _ => (0:ℝ)) from by funext x; simp [raises]]
    exact convexOn_const _ (convex_Icc u v)
  | @insert b s hb ih =>
    have i : ConvexOn ℝ (Icc u v) (fun z => z-b) := by
      simp only [sub_eq_add_neg]
      exact (convexOn_id (𝕜 := ℝ) (convex_Icc u v)).add_const (-b)
    have c := ((convexOn_const (0:ℝ) (convex_Icc u v)).sup i).smul (pos b (mem_insert_self ..))
    have h := ih (fun z hz => pos z (mem_insert_of_mem hz))
    have e : raises (insert b s) J = ramp b (J b) + raises s J := by
      funext x; simp [raises,sum_insert hb]
    rw [e]
    exact c.add h

theorem raised_join {f : ℝ → ℝ} {s : Finset ℝ} {J : ℝ → ℝ} {l r x : ℝ}
    (hl : HasDerivWithinAt f l (Iio x) x) (hr : HasDerivWithinAt f r (Ioi x) x)
    (h : l ≤ r + if x ∈ s then J x else 0) : Joined (f + raises s J) x := by
  have dl : HasDerivWithinAt (raises s J) (∑ b ∈ s, if b < x then J b else 0) (Iio x) x :=
    HasDerivWithinAt.fun_sum (fun b _ => ramp_left b (J b) x)
  have dr : HasDerivWithinAt (raises s J) (∑ b ∈ s, if b ≤ x then J b else 0) (Ioi x) x :=
    HasDerivWithinAt.fun_sum (fun b _ => ramp_right b (J b) x)
  refine ⟨_,_,hl.add dl,hr.add dr,?_⟩
  have e : (∑ b ∈ s, if b ≤ x then J b else 0) =
      (∑ b ∈ s, if b < x then J b else 0) + (if x ∈ s then J x else 0) := by
    rw [← sum_ite_eq' s x J,← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    rcases lt_trichotomy b x with a|rfl|a
    · simp [a,a.le,a.ne]
    · simp
    · simp [not_le.mpr a,not_lt.mpr a.le,a.ne']
  linarith
end
end T31.Jump

-- The local theorem audit includes private lemmas.
