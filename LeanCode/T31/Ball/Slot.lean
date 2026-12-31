module
public import T31.Ball.Endpoint

@[expose] public section
noncomputable section
namespace T31.Ball.Bern
set_option Elab.async false
set_option maxHeartbeats 250000

/-- R denotes the squared radius. δ is signed, a is a guaranteed floor on r. -/
structure Chart (γ R s lo hi : ℝ) (b : Fin 11 → ℝ) (left : Bool) where
  a : ℝ
  ξ : ℝ
  δ : ℝ
  floor : if left then a ≤ lo ∨ (a ≤ s ∧ 2*R ≤ (s-a)^2) else a ≤ s
  nonneg : 0 ≤ a ∧ 0 ≤ ξ
  denom : 0 < 8-s^2-a^2
  ratio : 4*(8-s^2-a^2)*ξ ≤ (s+a)^2
  direction : if left then δ ≤ 0 else 0 ≤ δ
  width : (if left then δ ≤ lo-s else hi-s ≤ δ) ∨ 2*R ≤ (1+2*ξ)*δ^2

theorem sharp {a s r L ξ : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hr : a ≤ r)
    (hd : 0 < 8-s^2-a^2) (hξ : 4*(8-s^2-a^2)*ξ ≤ (s+a)^2) (hL : 0 ≤ L)
    (g : (r^2-s^2)^2 ≤ 4*(8-s^2-r^2)*L) : ξ*(r-s)^2 ≤ L := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*(8-s^2-a^2) by linarith)
  have e := pow_le_pow_left₀ ha hr 2
  have t := pow_le_pow_left₀ (add_nonneg hs.le ha) (add_le_add_right hr s) 2
  nlinarith only [mul_le_mul_of_nonneg_right (hξ.trans t) (sq_nonneg (r-s)),g,
    mul_le_mul_of_nonneg_right e hL]

theorem along {δ u : ℝ} (h : (δ ≤ u ∧ u ≤ 0) ∨ (0 ≤ u ∧ u ≤ δ)) :
    ∃ x, (0 ≤ x ∧ x ≤ 1) ∧ u = δ*x := by
  rcases lt_trichotomy δ 0 with hd|hd|hd
  · rcases h with h|h
    · exact ⟨u/δ,⟨div_nonneg_of_nonpos h.2 hd.le,(div_le_iff_of_neg hd).mpr (by linarith)⟩,
        by field_simp [hd.ne]⟩
    · linarith
  · exact ⟨0,⟨le_rfl,by norm_num⟩,by rcases h with h|h <;> linarith⟩
  · rcases h with h|h
    · linarith
    · exact ⟨u/δ,⟨div_nonneg h.1 hd.le,(div_le_iff₀ hd).mpr (by linarith)⟩,by field_simp [hd.ne']⟩

theorem affine {γ s r p q L A B : ℝ} {b : Fin 11 → ℝ}
    (h0 : 0 ≤ truth γ s r p q A - pol b p q A)
    (h1 : 0 ≤ truth γ s r p q B - pol b p q B) (ha : A ≤ L) (hb : L ≤ B) :
    pol b p q L ≤ truth γ s r p q L := by
  rcases ha.eq_or_lt with rfl|ha
  · exact sub_nonneg.mp h0
  have h : 0 < B-A := sub_pos.mpr (ha.trans_le hb)
  apply le_of_mul_le_mul_left _ h
  have l := mul_nonneg (sub_nonneg.mpr hb) h0
  have u := mul_nonneg (sub_nonneg.mpr ha.le) h1
  unfold truth pol at l u ⊢
  linarith only [l,u]

theorem chart_ok {γ R s lo hi : ℝ} {b : Fin 11 → ℝ} {left : Bool}
    (d : Chart γ R s lo hi b left)
    (low : Envelope (side γ R s d.δ d.ξ b false)) (high : Envelope (side γ R s d.δ d.ξ b true))
    (hs : 0 < s) {r q L : ℝ} (hr : 0 < r)
    (hl : lo ≤ r) (hh : r ≤ hi) (hq : (r-s)^2 ≤ q) (hL : 0 ≤ L)
    (hm : L+q/2 ≤ R) (g : (r^2-s^2)^2 ≤ 4*(8-s^2-r^2)*L)
    (sgn : if left then r ≤ s else s ≤ r) :
    pol b ((r^2-s^2-q)/2) q L ≤ truth γ s r ((r^2-s^2-q)/2) q L := by
  have ha : d.a ≤ r := by
    have f := d.floor
    split at f
    · rcases f with f|⟨f,w⟩
      · exact f.trans hl
      · by_contra! h
        nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 2*s-r-d.a by linarith)]
    · split at sgn
      · contradiction
      · exact f.trans sgn
  have l := sharp d.nonneg.1 hs ha d.denom d.ratio hL g
  have hx : (d.δ ≤ r-s ∧ r-s ≤ 0) ∨ (0 ≤ r-s ∧ r-s ≤ d.δ) := by
    have hdir := d.direction
    have width := d.width
    have e : (1+2*d.ξ)*(r-s)^2 ≤ 2*R := by nlinarith only [hm,hq,l]
    have hξ : 0 < 1+2*d.ξ := by linarith [d.nonneg.2]
    cases left
    · right
      simp only [Bool.false_eq_true,↓reduceIte] at sgn hdir width
      refine ⟨by linarith,?_⟩
      rcases width with w|w
      · linarith
      · have := le_of_mul_le_mul_left (e.trans w) hξ
        nlinarith
    · left
      simp only [↓reduceIte] at sgn hdir width
      refine ⟨?_,by linarith⟩
      rcases width with w|w
      · linarith
      · have := le_of_mul_le_mul_left (e.trans w) hξ
        nlinarith
  obtain ⟨x,hx,hu⟩ := along hx
  obtain ⟨y,hy,ht⟩ := along (δ:=2*R-(1+2*d.ξ)*(r-s)^2) (u:=q-(r-s)^2)
    (Or.inr ⟨by linarith,by nlinarith only [l,hm]⟩)
  rw [mul_comm _ y] at ht
  have eq : q = (r-s)^2+(q-(r-s)^2) := by ring
  have ru : r = s+(r-s) := by ring
  exact affine (endpoint low hs hr hx hy hu ht eq ru)
    (endpoint high hs hr hx hy hu ht eq ru) l (by change L ≤ R-q/2; linarith only [hm])

theorem slot_ok {γ R s lo hi : ℝ} {b : Fin 11 → ℝ} (hs : 0 < s)
    (neg : Chart γ R s lo hi b true) (pos : Chart γ R s lo hi b false)
    (a : Envelope (side γ R s neg.δ neg.ξ b false)) (b₁ : Envelope (side γ R s neg.δ neg.ξ b true))
    (c : Envelope (side γ R s pos.δ pos.ξ b false)) (d : Envelope (side γ R s pos.δ pos.ξ b true)) :
    SlotOK γ R b s lo hi := by
  intro r q L hr hl hh hq hL hm g
  rcases le_total r s with e|e
  · exact chart_ok neg a b₁ hs hr hl hh hq hL hm g e
  · exact chart_ok pos c d hs hr hl hh hq hL hm g e
end T31.Ball.Bern
