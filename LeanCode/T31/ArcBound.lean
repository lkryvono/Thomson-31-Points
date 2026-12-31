module
public import T31.ArcSpeed

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace T31.One.Arc
open Real Speed
noncomputable section

def Bundle (a : Bool → ℕ) (x : ℝ) :=
  (a false:ℝ) ≤ x*S ∧ x*S ≤ a true

theorem small_error {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/2) :
    mon (4*8+1) x * S ≤ 1 := by
  have t := pow_le_pow_left₀ hx h (4*8+1)
  unfold mon S
  apply le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right t (by positivity : 0 ≤ ((4*8+1:ℕ):ℝ))) (by positivity))
  norm_num

def chooseB (p q c : ℕ) (up : Bool) := if up then q else Nat.sub p c
def selection (n l h ll hh : ℕ) :=
  chooseB (series ll hh n 1 l h C) (small.go ll hh n 1 l h 0) C

theorem rawsub {m n : ℕ} {a : ℝ} (pos : 0 ≤ a) (l : (m:ℝ)-n ≤ a) : ((Nat.sub m n):ℝ) ≤ a := sub_down pos l

theorem choose_ok {p q c : ℕ} {x : ℝ} (low : (p:ℝ)-c ≤ x*S) (hi : x*S ≤ q) (posX : 0 ≤ x) :
    Bundle (chooseB p q c) x := ⟨rawsub (mul_nonneg posX pos.le) low,hi⟩

theorem small_aux {z : ℝ} (n : ℕ) (bound : mon (4*n+1) z * S ≤ 1) (hz : 0 ≤ z) (h : z ≤ 1/2) {l h' ll hh : ℕ}
    (a : Band (z^(4*0+1)) l h') (b : Band (z^2) ll hh) :
    Bundle (selection n l h' ll hh) (arctan z) := by
  have h1 : z ≤ 1 := h.trans (by norm_num)
  have l := lower_series hz h1 b n 0 _ _ C a (by simp [poly])
  have u := upper_series b n 0 _ _ 0 a (by simp [poly])
  rw [zero_add,show 4*0+1=1 by decide] at l u
  have g := poly_bounds hz n
  apply choose_ok (p:=series ll hh n 1 _ _ C) (q:=small.go ll hh n 1 _ _ 0) (c:=C)
  · exact (sub_le_iff_le_add'.mpr l).trans (mul_le_mul_of_nonneg_right g.1 pos.le)
  · exact (mul_le_mul_of_nonneg_right g.2 pos.le).trans
      ((show (poly n z + mon (4*n+1) z) * S ≤ poly n z * S + 1 by
      rw [add_mul]; exact add_le_add (le_refl _) bound).trans u)
  exact (poly_nonneg hz h1 n).trans g.1

theorem small_bounds {x y : ℕ} (hy : 0 < y) (xy : x+x ≤ y) :
    Bundle (small x y) (arctan ((x:ℝ)/y)) := by
  let z := (x:ℝ)/y
  have hz : 0 ≤ z := by unfold z; positivity
  have h : z ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < (y:ℝ))).mpr
    linarith only [show (x:ℝ)+x ≤ y by exact_mod_cast xy]
  have h1 : z ≤ 1 := h.trans (by norm_num)
  have f := initial x y hy
  have a : Band (z^(4*0+1)) (x*S/y) (above (x*S) y) := by simpa [z] using f
  have b : Band (z^2) ((x*S/y)*(x*S/y)/S) (above (above (x*S) y * above (x*S) y) S) := by
    rw [sq]; exact f.mul f
  have aux := small_aux 8 (small_error hz h) hz h a b
  exact aux

theorem Bundle.sub {a : Bool → ℕ} {x c : ℝ} {l u : ℕ} (cert : Bundle a x)
    (low : (l:ℝ) ≤ c*S) (high : c*S ≤ u) (ok : x ≤ c) :
    Bundle (fun b => (if b then u else l) - a (!b)) (c-x) := by
  constructor
  · apply sub_down (mul_nonneg (sub_nonneg.mpr ok) pos.le)
    change (l:ℝ) - a true ≤ _
    linarith only [low,cert.2]
  apply le_trans _ (sub_up u (a false))
  linarith only [high,cert.1]

theorem nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ arctan t := by
  rw [← arctan_zero]
  exact arctan_strictMono.monotone h

theorem red_bounds {x y : ℕ} (hy : 0 < y) (xy : x ≤ y) :
    Bundle (red x y) (arctan ((x:ℝ)/y)) := by
  by_cases g : y < x+x
  · have p : 0 < x+y := by omega
    have q : y-x + (y-x) ≤ x+y := by omega
    have a := small_bounds p q
    rw [Nat.cast_add,Nat.cast_sub xy] at a
    have b := half_arc (x:=(x:ℝ)) (y:=(y:ℝ)) (by positivity) (by positivity) (by exact_mod_cast xy)
    have l : (7853981633:ℕ) ≤ (π/4)*(S:ℝ) := by unfold S; push_cast; linarith only [pi_gt_d20]
    have u : (π/4)*(S:ℝ) ≤ (7853981634:ℕ) := by unfold S; push_cast; linarith only [pi_lt_d20]
    have k : arctan (((y:ℝ)-x)/(x+y)) ≤ π/4 := by
      linarith only [b,nonneg (by positivity : 0 ≤ (x:ℝ)/y)]
    rw [b]
    simp only [Bundle,red,show Nat.blt y (Nat.add x x) = true from Nat.blt_eq.mpr g,if_true]
    exact a.sub l u k
  simp only [Bundle,red,show Nat.blt y (Nat.add x x) = false from Bool.eq_false_iff.mpr (fun z => g (Nat.blt_eq.mp z)),Bool.false_eq_true,if_false]
  exact small_bounds hy (le_of_not_gt g)

theorem atan_bounds {x y : ℕ} (hy : 0 < y) :
    Bundle (Speed.atan x y) (arctan ((x:ℝ)/y)) := by
  by_cases g : y < x
  · have xp : 0 < x := by omega
    have a := red_bounds (hy.trans g) g.le
    have b : arctan ((x:ℝ)/y) = π/2 - arctan ((y:ℝ)/x) := by
      rw [← arctan_inv_of_pos (by positivity : 0 < (y:ℝ)/x),inv_div]
    have l : (15707963267:ℕ) ≤ (π/2)*(S:ℝ) := by unfold S; push_cast; linarith only [pi_gt_d20]
    have u : (π/2)*(S:ℝ) ≤ (15707963268:ℕ) := by unfold S; push_cast; linarith only [pi_lt_d20]
    rw [b]
    simp only [Bundle,Speed.atan,show Nat.blt y x = true from Nat.blt_eq.mpr g,if_true]
    exact a.sub l u (arctan_lt_pi_div_two _).le
  simp only [Bundle,Speed.atan,show Nat.blt y x = false from Bool.eq_false_iff.mpr (fun z => g (Nat.blt_eq.mp z)),Bool.false_eq_true,if_false]
  exact red_bounds hy (le_of_not_gt g)
end
end T31.One.Arc
