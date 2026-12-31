module
public import T31.TwoSideSound

@[expose] public section

/-! Three marks in a supporting plane between two certified nodes. -/
noncomputable section
namespace T31.Two
open Finset
open scoped RealInnerProductSpace

/-- The numerical conditions for the interval between the lower node `Db` and the upper node `Da`: the angle step
is at most `d`, the loss `q` is covered, and the bounds `E` of the pairs are large enough. -/
def stepOK (Da Db : Node) (c d q : ℚ) (Ea da aa Eb db ab : ℤ) : Bool :=
  decide (Da.lam = Db.lam ∧ Da.lam ≤ 0 ∧ -Da.lam * 10 ≤ 2^60 ∧ 0 < Da.d ∧ 0 < Db.d ∧ 49 * Da.N ≤ 100 * Da.σ ∧
    49 * Db.N ≤ 100 * Db.σ ∧ 5 * Db.σ ≤ 3 * Db.N ∧ 0 < da ∧ 0 < aa ∧ 0 < db ∧ 0 < ab) &&
  (decide ((Db.h : ℚ) / Db.N < Da.h / Da.N ∧ (Da.h : ℚ) / Da.N ≤ Db.ζ / Db.N ∧ 0 ≤ c) &&
  (decide ((Db.σ : ℚ) / Db.N * (Da.h / Da.N) - Db.h / Db.N * (Da.σ / Da.N) ≤ 1/2 ∧
    (Db.σ : ℚ) / Db.N * (Da.h / Da.N) - Db.h / Db.N * (Da.σ / Da.N) ≤
      d * (1 - ((Db.σ : ℚ) / Db.N * (Da.h / Da.N) - Db.h / Db.N * (Da.σ / Da.N))^2) ∧ (Da.rc : ℚ) / Da.d ≤ 519/1000-d ∧ (Db.rc : ℚ) / Db.d ≤ 519/1000-d) &&
  (decide (((aa : ℚ) / da)^2 * (Db.σ / Db.N)^2 ≤ c^2 ∧ ((ab : ℚ) / db)^2 * (Db.σ / Db.N)^2 ≤ c^2) &&
  decide ((1 + 2*d/(519/1000-d))^3 * (2 + -Da.lam / 2^60 * (52/5 + 72/5/(519/1000-d))) * d^2 ≤ 8 * q ∧
    q ≤ Da.q / 2^60 ∧ q ≤ Db.q / 2^60 ∧ 9 * d^2 < 3 * (Ea / 2^20) ∧ 9 * d^2 < 3 * (Eb / 2^20)))))

theorem FreeOk.q_mono {N : ℕ} {g : ℕ → ℕ → ℝ} {lam H s m q q' Z ρ : ℝ} (f : FreeOk N g lam H s m q Z ρ) (h : q' ≤ q) (r0 : 0 < ρ) :
    FreeOk N g lam H s m q' Z ρ := fun z X r a b c e => by
  have := f z X r a b c e
  have k : 0 ≤ r⁻¹^3 := by have := r0.trans_le c; positivity
  have := mul_le_mul_of_nonneg_right h k
  linarith

theorem FreeOk.rho_mono {N : ℕ} {g : ℕ → ℕ → ℝ} {a b c d e f r s : ℝ}
    (h : FreeOk N g a b c d e f r) (le : r ≤ s) : FreeOk N g a b c d e f s :=
  fun _ _ _ a b c d => h _ _ _ a b (le.trans c) d

theorem colsOK_of {W : List ℤ} {S P0 P1 G : ℤ} {D : Node} {t : List ℕ} {E d a : ℤ} {l : List ℤ} (h : sideOK W S P0 P1 G D t E d a l = true) :
    colsOK D = true := by
  simp only [sideOK, Bool.and_eq_true] at h; exact h.1

set_option maxHeartbeats 1300000 in
theorem step {Y : Config} (hY : minimizes Y) (hU : energy Y ≤ U) (sep : ∀ i j, i ≠ j → 519/1000 ≤ ‖Y i - Y j‖)
    {n : V} (hn : ‖n‖ = 1) (a : Fin 3 → Label) (inj : Function.Injective a) {H : ℝ} (top : ∀ l, ⟪n, Y l⟫ ≤ H)
    (ha : ∀ j, ⟪n, Y (a j)⟫ = H) {c d q : ℚ} (side : ∀ j, (c : ℝ) ≤ ‖Y (a j) - Y (a (j+1))‖) {Da Db : Node}
    (na : NodeOK Da) (nb : NodeOK Db) {ta tb : List ℕ} {Ea da aa Eb db ab : ℤ} {la lb : List ℤ}
    {B : Series} (good : B.OK) (hp : ∀ i j, i ≠ j → hs 17 B.p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹)
    {gainA gainB : ℤ}
    (sa : sideOK B.W B.S (B.P.headD 0) (sumI B.P) gainA Da ta Ea da aa la = true)
    (sb : sideOK B.W B.S (B.P.headD 0) (sumI B.P) gainB Db tb Eb db ab lb = true)
    (bonus : ∀ X : Fin 3 → ℝ, (∀ j, X j = (⟪Y (a j), Y (a (j+1))⟫ - H^2) / (1 - H^2)) →
      (gainA : ℝ) / 2^40 * (1 + X 0 + X 1 + X 2) ≤ 0 ∧ (gainB : ℝ) / 2^40 * (1 + X 0 + X 1 + X 2) ≤ 0)
    (st : stepOK Da Db c d q Ea da aa Eb db ab = true) (h0 : (Db.h : ℝ) / Db.N ≤ H) (h1 : H ≤ Da.h / Da.N) : False := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at st
  obtain ⟨⟨l1, l2, l3, r1, r2, s1, s2, s3, da0, aa0, db0, ab0⟩, ⟨g1, g2, c0⟩, ⟨g3, g4, g5,g6⟩, ⟨x1, x2⟩, q1, q2, q3, f1, f2⟩ := st
  have ga := geo_sound na.1
  have gb := geo_sound nb.1
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a8, -, -, -, -, a13⟩ := ga
  obtain ⟨b1, b2, b3, b4, b5, b6, -, b8, -, -, -, -, b13⟩ := gb
  have Na : (0 : ℝ) < Da.N := by exact_mod_cast a3
  have Nb : (0 : ℝ) < Db.N := by exact_mod_cast b3
  have σb : (0 : ℝ) < Db.σ := by exact_mod_cast b2
  have a1' : (Da.h : ℝ)^2 + (Da.σ:ℝ)^2 = (Da.N:ℝ)^2 := by exact_mod_cast a1
  have b1' : (Db.h : ℝ)^2 + (Db.σ:ℝ)^2 = (Db.N:ℝ)^2 := by exact_mod_cast b1
  have ρa : (0 : ℝ) < (Da.rc : ℝ) / Da.d := by
    have : (0 : ℝ) < Da.rc := by exact_mod_cast a8
    have : (0 : ℝ) < Da.d := by exact_mod_cast a6
    positivity
  have ra := (Rat.cast_le (K := ℝ)).mpr g5
  have rb := (Rat.cast_le (K := ℝ)).mpr g6
  push_cast at ra rb
  have ρ0 := ρa.trans_le ra
  have fa := ((node_sound na).mono (N := 17) (by have := colsOK_of sa; simp only [colsOK, Bool.and_eq_true, Nat.blt_eq] at this; omega)
    (fun l h k => gN_zero (colsOK_of sa) h k)).rho_mono ra |>.q_mono (q' := q) (by exact_mod_cast q2) ρ0
  have fb := ((node_sound nb).mono (N := 17) (by have := colsOK_of sb; simp only [colsOK, Bool.and_eq_true, Nat.blt_eq] at this; omega)
    (fun l h k => gN_zero (colsOK_of sb) h k)).rho_mono rb |>.q_mono (q' := q) (by exact_mod_cast q3) ρ0
  have pa := side_sound good a13 sa aa0 (Xm := 1 - ((aa : ℝ) / da)^2 / 2) (by linarith)
  have pb := side_sound good b13 sb ab0 (Xm := 1 - ((ab : ℝ) / db)^2 / 2) (by linarith)
  rw [← l1] at fb
  rw [← l1] at pb
  have lam0 : (Da.lam : ℝ) ≤ 0 := by exact_mod_cast l2
  have lam1 : -(Da.lam : ℝ) * 10 ≤ 2^60 := by exact_mod_cast l3
  have sb2 : (0 : ℝ) < 2 * ((Db.σ : ℝ) / Db.N)^2 := by positivity
  have xx : ∀ y : ℝ, y^2 * ((Db.σ : ℝ) / Db.N)^2 ≤ (c : ℝ)^2 → 1 - (c : ℝ)^2 / (2 * ((Db.σ : ℝ) / Db.N)^2) ≤ 1 - y^2 / 2 := by
    intro y hy
    have : y^2 / 2 ≤ (c : ℝ)^2 / (2 * ((Db.σ : ℝ) / Db.N)^2) := by rw [le_div_iff₀ sb2]; linarith
    linarith
  have g3' := (Rat.cast_le (K := ℝ)).mpr g3
  have g4' := (Rat.cast_le (K := ℝ)).mpr g4
  have g5' := (Rat.cast_le (K := ℝ)).mpr g5
  have q1' := (Rat.cast_le (K := ℝ)).mpr q1
  have f1' := (Rat.cast_lt (K := ℝ)).mpr f1
  have f2' := (Rat.cast_lt (K := ℝ)).mpr f2
  push_cast at g3' g4' g5' q1' f1' f2'
  refine no_three hY hU hn a inj top ha sep (by norm_num) side (by exact_mod_cast c0) hp
    (tv_nonneg ta) (tv_nonneg tb) (wv_ok good) (L := -Da.lam / 2^60) (d := d) (ρ := 519/1000-(d : ℝ)) (q := q)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h0 h1 ?_ ?_ ?_ ?_ ρ0 ?_ (xx _ ?_) (xx _ ?_) fa fb pa pb bonus ?_ ?_ ?_
  · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg lam0 (by positivity)), neg_div]
  · rw [div_le_iff₀ (by positivity)]; linarith
  · have : (0 : ℝ) ≤ Db.h := by exact_mod_cast b4
    positivity
  · exact_mod_cast g1
  · rw [le_div_iff₀ Na]; have : 49 * (Da.N : ℝ) ≤ 100 * Da.σ := by exact_mod_cast s1
    linarith
  · field_simp; linarith
  · rw [le_div_iff₀ Nb]; have : 49 * (Db.N : ℝ) ≤ 100 * Db.σ := by exact_mod_cast s2
    linarith
  · field_simp; linarith
  · rw [div_le_iff₀ Nb]; have : 5 * (Db.σ : ℝ) ≤ 3 * Db.N := by exact_mod_cast s3
    linarith
  · refine h1.trans (div_le_div_of_nonneg_right ?_ Na.le); exact_mod_cast a5
  · refine h1.trans ?_; exact_mod_cast g2
  · exact g3'
  · exact g4'
  · linarith
  · exact_mod_cast x1
  · exact_mod_cast x2
  · exact q1'
  · exact f1'
  · exact f2'

end T31.Two

-- The local theorem audit includes private lemmas.
