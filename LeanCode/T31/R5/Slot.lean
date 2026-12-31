module
public import T31.R5.SlotS
public import T31.R5.P1
public import T31.Ball.Slot

@[expose] public section

/-! From the kernel checks of the boxes to the scalar inequalities. -/

namespace T31.Ball.Cert
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open MvPolynomial Finset Kro

theorem mob {p q r : ℝ} (h1 : p ≤ r) (h2 : r < q) : ∃ x : ℝ, 0 ≤ x ∧ p + q * x = r * (1 + x) := by
  have a : 0 < q - r := by linarith
  refine ⟨(r - p) / (q - r), div_nonneg (by linarith) a.le, ?_⟩
  field_simp
  ring

/-- The quantities of a box at a point. -/
theorem boxB_eq {V F S w0 w1 : ℕ} {P0 P1 : ℤ} {x y v s u w t : ℝ} (hs : (S : ℝ) + (S + 2) * v = 2 ^ 30 * s * (1 + v))
    (hu : (P0 : ℝ) + P1 * x = 2 ^ 30 * u * (1 + x)) (hw : (w0 : ℝ) + w1 * y = w * (1 + y))
    (ht : w * (V - (16777216 + F) * (2 ^ 30 * u) ^ 2) = 1073741824 * (2 ^ 84 * t)) (k : Bx ℝ → ℝ → ℝ → ℝ) (D X H : ℝ) (hD : D = 2 ^ 30 * (1 + v)) (hX : X = 1 + x)
    (hH : H = 2 ^ 85 * ((1 + v) * ((1 + x) ^ 2 * (1073741824 * (1 + y))))) :
    boxB (ringAr ℝ) V F S w0 w1 P0 P1 x y v k =
      k ⟨s * D, (s + u) * D * X, D, X, H, (((s + u) ^ 2 - s ^ 2 - (u ^ 2 + t)) / 2) * H, (u ^ 2 + t) * H⟩ (2 * (F / (2:ℝ)^25 * u^2) * H) (2 * ((V / 2 ^ 84 - (u ^ 2 + t)) / 2) * H) := by
  subst hD hX hH
  refine (show ∀ {a b : Bx ℝ} {d e f g : ℝ}, a = b → d = e → f = g → k a d f = k b e g by intros; subst_vars; rfl) ?_ ?_ ?_
  · rw [Bx.mk.injEq]
    simp only [num, ringAr, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.add_eq, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat, Int.cast_one, Int.cast_add, hs, hu, hw]
    have ht' : w * (V * ((1 + x) * (1 + x)) - (16777216 + F) * (2 ^ 30 * u * (1 + x) * (2 ^ 30 * u * (1 + x)))) = 1073741824 * (2 ^ 84 * t) * (1 + x) ^ 2 := by
      rw [← ht]; ring
    have e : w * (1 + y) * (V * ((1 + x) * (1 + x)) - (16777216 + F) * (2 ^ 30 * u * (1 + x) * (2 ^ 30 * u * (1 + x)))) = 1073741824 * (2 ^ 84 * t) * (1 + x) ^ 2 * (1 + y) := by
      rw [← ht']; ring
    rw [e]
    refine ⟨by ring, by ring, by ring, ?_, by ring, by ring, by ring⟩
    push_cast
  · simp only [num, ringAr, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.add_eq, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat, Int.cast_one, Int.cast_add, hu]
    ring
  · simp only [num, ringAr, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.add_eq, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat, Int.cast_one, Int.cast_add, hs, hu, hw]
    have e : w * (1 + y) * (V * ((1 + x) * (1 + x)) - (16777216 + F) * (2 ^ 30 * u * (1 + x) * (2 ^ 30 * u * (1 + x)))) = 1073741824 * (2 ^ 84 * t) * (1 + x) ^ 2 * (1 + y) := by
      linear_combination (1 + x) ^ 2 * (1 + y) * ht
    rw [e]
    ring

theorem dif0_eq (g b : ℕ) {s r D X H p q : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) :
    dif0 (ringAr ℝ) g b ⟨s * D, r * D * X, D, X, H, p * H, q * H⟩ =
      17179869184 * 2 ^ 34 * H ^ 4 * (r ^ 3 * s ^ 3 * D ^ 6 * X ^ 3) *
        (truth (g / 1073741824) s r p q 0 - pol (fun k => wt b k) p q 0) := by
  simp only [dif0, num, ringAr, truth, pol, wt, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Int.cast_ofNat, Int.cast_add, Int.cast_mul, fv]
  generalize (dec 44 41 b 0 : ℝ) = b0
  generalize (dec 44 41 b 1 : ℝ) = b1
  generalize (dec 44 41 b 2 : ℝ) = b2
  generalize (dec 44 41 b 3 : ℝ) = b3
  generalize (dec 44 41 b 4 : ℝ) = b4
  generalize (dec 44 41 b 5 : ℝ) = b5
  generalize (dec 44 41 b 6 : ℝ) = b6
  field_simp
  ring

theorem dif1_eq (g b : ℕ) {s r D X H p q : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) (L : ℝ) :
    2 * L * H * dif1 (ringAr ℝ) g b ⟨s * D, r * D * X, D, X, H, p * H, q * H⟩ =
      17179869184 * 2 ^ 34 * H ^ 4 * (r ^ 3 * s ^ 3 * D ^ 6 * X ^ 3) *
        ((truth (g / 1073741824) s r p q L - pol (fun k => wt b k) p q L) - (truth (g / 1073741824) s r p q 0 - pol (fun k => wt b k) p q 0)) := by
  simp only [dif1, num, ringAr, truth, pol, wt, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Int.cast_ofNat, Int.cast_add, Int.cast_mul, fv]
  generalize (dec 44 41 b 7 : ℝ) = b7
  generalize (dec 44 41 b 8 : ℝ) = b8
  generalize (dec 44 41 b 9 : ℝ) = b9
  generalize (dec 44 41 b 10 : ℝ) = b10
  field_simp
  ring

/-- The inequality at one point, for the two ends of the range of `L`. -/
def Pt (V F g b : ℕ) (s u t : ℝ) : Prop :=
  ∀ L : ℝ, F / (2:ℝ)^25 * u^2 ≤ L → L ≤ (V / 2 ^ 84 - (u ^ 2 + t)) / 2 →
    pol (fun k => wt b k) (((s + u) ^ 2 - s ^ 2 - (u ^ 2 + t)) / 2) (u ^ 2 + t) L ≤
      truth (g / 1073741824) s (s + u) (((s + u) ^ 2 - s ^ 2 - (u ^ 2 + t)) / 2) (u ^ 2 + t) L

def leafB (wd V F g b S w0 w1 : ℕ) (P0 P1 : ℤ) : Prop :=
  nonneg wd 660 (box0 intAr V F g b S w0 w1 P0 P1 (pw wd) (pw (Nat.mul wd 12)) (pw (Nat.mul wd 60))) = true ∧
  nonneg wd 660 (box1 intAr V F g b S w0 w1 P0 P1 (pw wd) (pw (Nat.mul wd 12)) (pw (Nat.mul wd 60))) = true

theorem eval_box {S : Type} [CommRing S] (f : MvPolynomial (Fin 3) ℤ →+* S) (V F g b N w0 w1 : ℕ) (P0 P1 : ℤ) :
    f (box0 (ringAr _) V F g b N w0 w1 P0 P1 (X 0) (X 1) (X 2)) = box0 (ringAr S) V F g b N w0 w1 P0 P1 (f (X 0)) (f (X 1)) (f (X 2)) ∧
    f (box1 (ringAr _) V F g b N w0 w1 P0 P1 (X 0) (X 1) (X 2)) = box1 (ringAr S) V F g b N w0 w1 P0 P1 (f (X 0)) (f (X 1)) (f (X 2)) :=
  ⟨map_box0 f .., map_box1 f ..⟩

theorem leaf {V F g b S w0 w1 : ℕ} {P0 P1 : ℤ} (hg : g ≤ 1073741824) (z : Sz V F S w0 w1 P0 P1) (h : leafB 896 V F g b S w0 w1 P0 P1)
    {s u w t : ℝ} (hs0 : 0 < s) (hr0 : 0 < s + u) (hs1 : (S : ℝ) ≤ 2 ^ 30 * s) (hs2 : 2 ^ 30 * s < S + 2)
    (hu1 : (P0 : ℝ) ≤ 2 ^ 30 * u) (hu2 : 2 ^ 30 * u < P1) (hw1 : (w0 : ℝ) ≤ w) (hw2 : w < w1)
    (ht : w * (V - (16777216 + F) * (2 ^ 30 * u) ^ 2) = 1073741824 * (2 ^ 84 * t)) : Pt V F g b s u t := by
  obtain ⟨v, hv, ev⟩ := mob hs1 hs2
  obtain ⟨x, hx, ex⟩ := mob hu1 hu2
  obtain ⟨y, hy, ey⟩ := mob hw1 hw2
  have pt : ∀ i, 0 ≤ (![x, y, v] : Fin 3 → ℝ) i := by intro i; fin_cases i <;> assumption
  have pe : (pw 896 : ℤ) = eval (fun i => (2 : ℤ) ^ (896 * gs i)) (X 0 : MvPolynomial (Fin 3) ℤ) ∧
      pw (Nat.mul 896 12) = eval (fun i => (2 : ℤ) ^ (896 * gs i)) (X 1 : MvPolynomial (Fin 3) ℤ) ∧
      pw (Nat.mul 896 60) = eval (fun i => (2 : ℤ) ^ (896 * gs i)) (X 2 : MvPolynomial (Fin 3) ℤ) := by
    simp only [eval_X]
    exact ⟨pw_cast _, pw_cast _, pw_cast _⟩
  unfold leafB at h
  rw [intAr_eq, pe.1, pe.2.1, pe.2.2, ← (eval_box (eval _) V F g b S w0 w1 P0 P1).1, ← (eval_box (eval _) V F g b S w0 w1 P0 P1).2] at h
  have a0 := nonneg_sound (T.box0 hg z) (by norm_num) h.1 pt
  have a1 := nonneg_sound (T.box1 hg z) (by norm_num) h.2 pt
  rw [show aeval (![x, y, v] : Fin 3 → ℝ) (box0 (ringAr _) V F g b S w0 w1 P0 P1 (X 0) (X 1) (X 2)) = _ from
    (eval_box (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom V F g b S w0 w1 P0 P1).1] at a0
  rw [show aeval (![x, y, v] : Fin 3 → ℝ) (box1 (ringAr _) V F g b S w0 w1 P0 P1 (X 0) (X 1) (X 2)) = _ from
    (eval_box (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom V F g b S w0 w1 P0 P1).2] at a1
  have q0 : (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom (X 0) = x := aeval_X _ _
  have q1 : (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom (X 1) = y := aeval_X _ _
  have q2 : (aeval (R := ℤ) (![x, y, v] : Fin 3 → ℝ)).toRingHom (X 2) = v := aeval_X _ _
  rw [q0, q1, q2] at a0 a1
  have d1 : 0 < 1 + v := by linarith
  have d2 : 0 < 1 + x := by linarith
  have d3 : 0 < 1 + y := by linarith
  unfold box0 at a0
  unfold box1 at a1
  rw [boxB_eq ev ex ey ht _ _ _ _ rfl rfl rfl] at a0
  change 0 ≤ dif0 (ringAr ℝ) g b _ + _ * dif1 (ringAr ℝ) g b _ at a0
  rw [dif0_eq g b hs0.ne' hr0.ne', dif1_eq g b hs0.ne' hr0.ne', ← mul_add, add_comm _ (_ - _), sub_add_cancel] at a0
  rw [boxB_eq ev ex ey ht _ _ _ _ rfl rfl rfl] at a1
  change 0 ≤ dif0 (ringAr ℝ) g b _ + _ * dif1 (ringAr ℝ) g b _ at a1
  rw [dif0_eq g b hs0.ne' hr0.ne', dif1_eq g b hs0.ne' hr0.ne', ← mul_add, add_comm _ (_ - _), sub_add_cancel] at a1
  have a0 := nonneg_of_mul_nonneg_right a0 (by positivity)
  have a1 := nonneg_of_mul_nonneg_right a1 (by positivity)
  intro L hL hM
  exact Bern.affine a0 a1 hL hM

theorem cover_sound {V F g b S : ℕ} (hg : g ≤ 1073741824) (hV : V ≤ 2 ^ 84) (hF : F ≤ 2 ^ 48) (hS : S ≤ 2 ^ 31) {s u w t : ℝ} (hs0 : 0 < s) (hr0 : 0 < s + u)
    (hs1 : (S : ℝ) ≤ 2 ^ 30 * s) (hs2 : 2 ^ 30 * s < S + 2) (ht : w * (V - (16777216 + F) * (2 ^ 30 * u) ^ 2) = 1073741824 * (2 ^ 84 * t)) :
    ∀ (T : Tr) (w0 w1 : ℕ) (P0 P1 : ℤ), cover 896 V F g b S T w0 w1 P0 P1 = true → (P0 : ℝ) ≤ 2 ^ 30 * u → 2 ^ 30 * u < P1 →
      (w0 : ℝ) ≤ w → w < w1 → Pt V F g b s u t := by
  intro T
  induction T with
  | l =>
    intro w0 w1 P0 P1 h hu1 hu2 hw1 hw2
    change (Nat.ble w1 1073741825 && (decide (Int.natAbs P0 ≤ 1073741824) && decide (Int.natAbs P1 ≤ 1073741824)) && (Nat.ble w0 1073741825) && _ && _) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨c1, c2, c3⟩, c4⟩, c5⟩, c6⟩ := h
    exact leaf hg ⟨hV, hF, hS, Nat.le_of_ble_eq_true c4, Nat.le_of_ble_eq_true c1, abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩ ⟨c5, c6⟩ hs0 hr0 hs1 hs2 hu1 hu2 hw1 hw2 ht
  | r m a b ia ib =>
    intro w0 w1 P0 P1 h hu1 hu2 hw1 hw2
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rcases lt_or_ge (2 ^ 30 * u) (m : ℝ) with c | c
    · exact ia _ _ _ _ h1 hu1 c hw1 hw2
    · exact ib _ _ _ _ h2 c hu2 hw1 hw2
  | w m a b ia ib =>
    intro w0 w1 P0 P1 h hu1 hu2 hw1 hw2
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rcases lt_or_ge w (m : ℝ) with c | c
    · exact ia _ _ _ _ h1 hu1 hu2 hw1 c
    · exact ib _ _ _ _ h2 hu1 hu2 c hw2

end T31.Ball.Cert
