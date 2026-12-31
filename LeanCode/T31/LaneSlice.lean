module
public import T31.LaneNormalize
public import T31.LaneSlack

@[expose] public section

/-! Charges per axis. The mesh endpoints are allowed to coincide.
 All quantities except the positions of breakpoints are in chord units. -/
namespace T31.One.Lane
open Face Set
noncomputable section
set_option maxHeartbeats 650000

theorem mix_in {l h t : ℝ} (lh : l ≤ h) (ht : inside t) : mixR t l h ∈ Icc l h := by
  constructor
  · simpa only [mixR,show (1-t)*l + t*l = l by ring] using mix_mono ht (le_refl l) lh
  · simpa only [mixR,show (1-t)*h + t*h = h by ring] using mix_mono ht lh (le_refl h)

theorem mix_exists {l h r : ℝ} (a : l ≤ r) (b : r ≤ h) :
    ∃ t, inside t ∧ mixR t l h = r := by
  rcases (a.trans b).eq_or_lt with e|e
  · exact ⟨0,in0,by simp [mixR,le_antisymm a (b.trans e.ge)]⟩
  have p := sub_pos.mpr e
  refine ⟨(r-l)/(h-l),⟨div_nonneg (sub_nonneg.mpr a) p.le,
    (div_le_one p).mpr (sub_le_sub b (le_refl l))⟩,?_⟩
  unfold mixR
  field_simp
  ring

def payF (P : ℝ → ℝ) (l h a j : ℝ) :=
  ∃ (C : ℝ) (s : Finset ℝ) (J : ℝ → ℝ),
    SpanData (fun t => P (mixR t l h)) l h C j s J ∧ scale*(h-l)^2*C/2 ≤ a

/-- On a singleton slice just the signs of the three fees are needed. -/
def AxisPaid (P : ℝ → ℝ) (l h u v a j k : ℝ) :=
  (l = h ∧ 0 ≤ a ∧ 0 ≤ j ∧ 0 ≤ k) ∨ (payF P l h a j ∧ Penalized l h u v k)

theorem along_uniform {t a j : ℝ} (c : ℝ) (ht : inside t) (ha : 0 ≤ a) (hj : 0 ≤ j) :
    along (fun _ => c) t a j := by
  unfold along mixR
  have h := mul_nonneg (mul_nonneg ha ht.1) (sub_nonneg.mpr ht.2)
  linarith only [h,hj]

theorem AxisPaid.lines {P : ℝ → ℝ} {l h u v a j k t : ℝ}
    (p : AxisPaid P l h u v a j k) (c : ℝ) (ht : inside t) :
    along (fun x => c - scale*P (mixR x l h)) t a j ∧
    along (fun x => scale*slack (mixR x l h) u v) t 0 k := by
  rcases p with ⟨rfl,a0,j0,k0⟩|⟨⟨C,s,J,d,bd⟩,g⟩
  · have eq (x : ℝ) : mixR x l l = l := by unfold mixR;ring
    simp only [eq]
    exact ⟨along_uniform _ ht a0 j0,along_uniform _ ht le_rfl k0⟩
  exact ⟨(d.mesh c bd).atPoint ht,along_slack ht g⟩

def dueCube (P : Cube) (l h : Fin 3 → ℝ) (o : ℝ) : Cube :=
  fun x y z => o - scale * P (mixR x (l 0) (h 0)) (mixR y (l 1) (h 1)) (mixR z (l 2) (h 2))

structure AxisData (P : Cube) (l h : Fin 3 → ℝ) (a b c j k : ℝ) : Prop where
  charges : ∃ d e f g m n : ℝ, d+e+f ≤ j ∧ g+m+n ≤ k ∧
    (∀ y ∈ Icc (l 1) (h 1), ∀ z ∈ Icc (l 2) (h 2),
      AxisPaid (fun x => P x y z) (l 0) (h 0) y z a d g) ∧
    (∀ z ∈ Icc (l 2) (h 2), ∀ x ∈ Icc (l 0) (h 0),
      AxisPaid (fun y => P x y z) (l 1) (h 1) z x b e m) ∧
    (∀ x ∈ Icc (l 0) (h 0), ∀ y ∈ Icc (l 1) (h 1),
      AxisPaid (fun z => P x y z) (l 2) (h 2) x y c f n)

theorem AxisData.lines {P : Cube} {l h : Fin 3 → ℝ} {a b c j k u v w : ℝ}
    (p : AxisData P l h a b c j k) (o : ℝ)
    (l0 : l 0 ≤ h 0) (l1 : l 1 ≤ h 1) (l2 : l 2 ≤ h 2)
    (hu : inside u) (hv : inside v) (hw : inside w) :
    Lines (dueCube P l h o) u v w a b c j ∧ Lines (cubeH l h) u v w 0 0 0 k := by
  obtain ⟨d,e,f,g,m,n,js,ks,X,Y,Z⟩ := p.charges
  have A (s t : ℝ) (hs : inside s) (ht : inside t) :=
    (X _ (mix_in l1 hs) _ (mix_in l2 ht)).lines o hu
  have B (s t : ℝ) (hs : inside s) (ht : inside t) :=
    (Y _ (mix_in l2 ht) _ (mix_in l0 hs)).lines o hv
  have C (s t : ℝ) (hs : inside s) (ht : inside t) :=
    (Z _ (mix_in l0 hs) _ (mix_in l1 ht)).lines o hw
  refine ⟨⟨d,e,f,js,fun s t x y => (A s t x y).1,fun s t x y => (B s t x y).1,
    fun s t x y => (C s t x y).1⟩,g,m,n,ks,fun s t x y => (A s t x y).2,?_,?_⟩
  · intro s t x y
    have eq : (fun r => cubeH l h s r t) = fun r =>
        scale*slack (mixR r (l 1) (h 1)) (mixR t (l 2) (h 2)) (mixR s (l 0) (h 0)) :=
      funext fun _ => congrArg (scale*·) (slack_cycle ..)
    rw [eq];exact (B s t x y).2
  · intro s t x y
    have eq : (fun r => cubeH l h s t r) = fun r =>
        scale*slack (mixR r (l 2) (h 2)) (mixR s (l 0) (h 0)) (mixR t (l 1) (h 1)) :=
      funext fun _ => congrArg (scale*·) (slack_cycle ..).symm
    rw [eq];exact (C s t x y).2
end
end T31.One.Lane

-- The local theorem audit includes private lemmas.
