module
public import T31.Dchord
public import T31.RadReal

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Z
noncomputable section

theorem affine_mem {u a b : ℝ} (h : a ≤ b) (p : 0 ≤ u) (q : u ≤ 1) : mixR u a b ∈ Set.Icc a b :=
  ⟨by unfold mixR; nlinarith,by unfold mixR; nlinarith⟩

theorem affine_param {a b s : ℝ} (h : a < b) (hs : s ∈ Set.Icc a b) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ s = mixR u a b := by
  refine ⟨(s-a)/(b-a),div_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (by linarith [hs.2]),?_⟩
  have := sub_pos.mpr h
  unfold mixR
  field_simp
  ring

theorem interp0 {f g k : ℝ → ℝ} {a b C u : ℝ} (h : a < b)
    (df : ∀ s ∈ Set.Icc a b, HasDerivAt f (g s) s)
    (dg : ∀ s ∈ Set.Icc a b, HasDerivAt g (k s) s)
    (dd : ∀ s ∈ Set.Icc a b, k s ≤ C) (p : 0 ≤ u) (q : u ≤ 1) :
    mixR u (f a) (f b) - C*(b-a)^2/2*(u*(1-u)) ≤ f (mixR u a b) := by
  have t := T31.Face.interp h df dg dd (affine_mem h.le p q)
  have := sub_pos.mpr h
  rw [show (b-mixR u a b)/(b-a)=1-u by unfold mixR;field_simp;ring,
    show (mixR u a b-a)/(b-a)=u by unfold mixR;field_simp;ring] at t
  unfold mixR at *
  linarith only [t]

theorem interp1 {f g k : ℝ → ℝ} {a b C u x y : ℝ} (h : a < b)
    (df : ∀ s ∈ Set.Icc a b, HasDerivAt f (g s) s)
    (dg : ∀ s ∈ Set.Icc a b, HasDerivAt g (k s) s)
    (dd : ∀ s ∈ Set.Icc a b, k s ≤ C) (p : 0 ≤ u) (q : u ≤ 1) (c : 0 ≤ C)
    (ha : x + C*(b-a)^2/8 ≤ f a) (hb : y + C*(b-a)^2/8 ≤ f b) :
    mixR u x y ≤ f (mixR u a b) := by
  apply le_trans _ (interp0 h df dg dd p q)
  have v := mul_nonneg (mul_nonneg c (sq_nonneg (b-a))) (sq_nonneg (u-1/2))
  unfold mixR
  linarith only [v,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr q),mul_le_mul_of_nonneg_left hb p]

theorem interp2 (n : ℕ) {a b c s : ℝ} (h : a < b) (l : 0 ≤ a) (r : b ≤ 2)
    (ha : c + bound n * (b-a)^2/8 ≤ P2 n a) (hb : c + bound n * (b-a)^2/8 ≤ P2 n b)
    (hs : s ∈ Set.Icc a b) : c ≤ P2 n s := by
  obtain ⟨u,p,q,rfl⟩ := affine_param h hs
  have w := interp1 h (fun x _ => P2' n x) (fun x _ => P3' n x) (fun x hx =>
    (le_abs_self _).trans (P4_bound n x (l.trans hx.1) (hx.2.trans r))) p q (nbound n) ha hb
  rwa [show mixR u c c = c by unfold mixR;ring] at w

theorem interpP (n : ℕ) {a b v u x y : ℝ} (h : a < b) (l : 0 ≤ a) (r : b ≤ 2)
    (p : 0 ≤ u) (q : u ≤ 1) (z : 0 ≤ v)
    (ha : -v + bound n * (b-a)^2/8 ≤ P2 n a) (hb : -v + bound n * (b-a)^2/8 ≤ P2 n b)
    (xa : x + 2*v*(b-a)^2/8 ≤ -2 * Z n 0 a)
    (xb : y + 2*v*(b-a)^2/8 ≤ -2 * Z n 0 b) :
    mixR u x y ≤ -2 * Z n 0 (mixR u a b) := by
  refine interp1 (f:=fun r => -2*Z n 0 r) (g:=fun r => -2*P1 n r) (k:=fun r => -2*P2 n r)
    h (fun s _ => (Z' n 0 s).const_mul _) (fun s _ => (P1' n s).const_mul _) ?_ p q (by positivity) xa xb
  exact fun s hs => by linarith only [interp2 n h l r ha hb hs]

theorem interpInv {a b u x y : ℝ} (h : a < b) (l : 0.852 ≤ a)
    (p : 0 ≤ u) (q : u ≤ 1) (xa : x + 4*(b-a)^2/8 ≤ a⁻¹) (xb : y + 4*(b-a)^2/8 ≤ b⁻¹) :
    mixR u x y ≤ (mixR u a b)⁻¹ := by
  have pos (s : ℝ) (hs : s ∈ Set.Icc a b) : 0 < s := by linarith [hs.1]
  refine interp1 (f:=fun s => s⁻¹) (g:=fun s => -(1/s^2)) (k:=fun s => 2/s^3)
    h ?_ ?_ ?_ p q (by norm_num) xa xb
  · intro s hs
    exact ((hasDerivAt_id' s).inv (pos s hs).ne').congr_deriv (by ring)
  · intro s hs
    have := pos s hs
    refine (((hasDerivAt_const s (1:ℝ)).div (hasDerivAt_pow 2 s) (by positivity)).neg).congr_deriv ?_
    norm_num
    field_simp
  intro s hs
  rw [div_le_iff₀ (by have := pos s hs; positivity)]
  have g : (0.852:ℝ)^3 ≤ s^3 := pow_le_pow_left₀ (by norm_num) (l.trans hs.1) _
  linarith

theorem interpSquare {a b u x y : ℝ} (p : 0 ≤ u) (q : u ≤ 1)
    (xa : x + 2*(b-a)^2/8 ≤ a^2) (xb : y + 2*(b-a)^2/8 ≤ b^2) :
    mixR u x y ≤ (mixR u a b)^2 := by
  unfold mixR
  linarith only [sq_nonneg ((b-a)*(u-1/2)),
    mul_le_mul_of_nonneg_left xa (sub_nonneg.mpr q),mul_le_mul_of_nonneg_left xb p]
end
end T31.One.Lane
