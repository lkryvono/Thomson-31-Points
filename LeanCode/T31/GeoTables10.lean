module
public import T31.GeoAxis10
@[expose] public section
/-! # The tables of one and of two axes, the heights and the dead cells -/
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face CaseGeometry
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option linter.all false

variable {d : Data} {l B B' : ℕ} {X Y Z : AxG} {wm W dt wm' W' dt' wm'' W'' dt'' : ℕ}

/-! ## one axis -/
theorem pos_split {a b x : ℝ} (h : a < b) : x = lerp (T31.Face.pos a b x) a b := by
  have : b-a ≠ 0 := (sub_pos.mpr h).ne'
  unfold lerp T31.Face.pos
  field_simp
  ring
theorem sq_lerp {a b x : ℝ} (h : a < b) : lerp (T31.Face.pos a b x) (a^2) (b^2) = x^2 + 2*bump a b x := by
  have : b-a ≠ 0 := (sub_pos.mpr h).ne'
  unfold lerp T31.Face.pos bump
  field_simp
  ring

/-- `t ≤ 2^28 cos`, `c ≤ 2^28 (1 - cos)` minus the fee of the interpolation -/
def tcChk (X : AxG) (wm : ℕ) (t c : ℕ → ℕ) : Bool :=
  bindN (Nat.mul 268435456 (Nat.mul wm wm)) fun w => all9 fun i =>
    Nat.ble (Nat.mul (t i) UN) (Nat.mul 268435456 (X.t i)) &&
    Nat.ble (Nat.add (Nat.mul (c i) 80000000000000000000000) w) (Nat.mul 1073741824 (Nat.mul (X.n i) (X.n i)))

theorem tcChk_ok (h : AxR d l B X wm W dt) {t c : ℕ → ℕ} (k : tcChk X wm t c = true) {j : ℕ} (hj : j<8)
    (q : 8*B+j < 22*2^l) {y : ℝ} (hy : y ∈ Set.Icc (X.r j) (X.r (j+1))) :
    mean1 (T31.Face.pos (X.r j) (X.r (j+1)) y) (fp28 ∘ t) j ≤ co y ∧
    mean1 (T31.Face.pos (X.r j) (X.r (j+1)) y) (fp28 ∘ c) j ≤ 1 - co y := by
  unfold tcChk at k
  rw [bindN_eq] at k
  have k := all9_ok k
  simp only [Bool.and_eq_true,Nat.ble_eq] at k
  have up : X.r j < X.r (j+1) := div_lt_div_of_pos_right (by exact_mod_cast (h.step j hj q).1) scale_pos
  have pm := pos_mem up hy
  have u0 := UU_pos
  have T (i : ℕ) (hi : i<9) : fp28 (t i) ≤ co (X.r i) := by
    have a : ((t i*UN:ℕ):ℝ) ≤ ((268435456*X.t i:ℕ):ℝ) := by exact_mod_cast (k i hi).1
    push_cast [UN_eq] at a
    rw [h.good.t i hi] at a
    unfold fp28
    rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right (a := UU) ?_ u0
    norm_num;linarith only [a]
  have s0 : (scale:ℝ)^2 = 10^22 := by rw [scale_eq];norm_num
  have C (i : ℕ) (hi : i<9) : fp28 (c i) + ((wm:ℝ)/scale)^2/8 ≤ (X.r i)^2/2 := by
    have a : ((c i*80000000000000000000000+268435456*(wm*wm):ℕ):ℝ) ≤ ((1073741824*(X.n i*X.n i):ℕ):ℝ) := by
      exact_mod_cast (k i hi).2
    push_cast at a
    unfold fp28 AxG.r
    rw [div_pow,div_pow,s0,show (c i:ℝ)/2^28 + (wm:ℝ)^2/10^22/8 = (c i*8*10^22+2^28*(wm:ℝ)^2)/(2^28*8*10^22) by ring,
      show (X.n i:ℝ)^2/10^22/2 = (2^28*4*(X.n i:ℝ)^2)/(2^28*8*10^22) by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_num;linarith only [a]
  have wd : (X.r (j+1)-X.r j)^2/8 ≤ ((wm:ℝ)/scale)^2/8 := by
    have s := h.step j hj q
    have a : (X.n (j+1):ℝ)-X.n j ≤ wm := by have : (X.n (j+1):ℝ) ≤ ((X.n j+wm:ℕ):ℝ) := by exact_mod_cast s.2
                                            push_cast at this;linarith only [this]
    have b : 0 ≤ X.r (j+1)-X.r j := by linarith only [up]
    have e : X.r (j+1)-X.r j ≤ (wm:ℝ)/scale := by unfold AxG.r;rw [← sub_div];exact div_le_div_of_nonneg_right a scale_pos.le
    linarith only [pow_le_pow_left₀ b e 2]
  constructor
  · refine (lerp_mono pm (T j (by omega)) (T (j+1) (by omega))).trans ?_
    have s := sq_lerp (x := y) up
    have b := bump_nonneg hy
    rw [co_def,co_def,co_def]
    unfold lerp at s ⊢
    linarith only [s,b]
  · have m := lerp_mono pm (C j (by omega)) (C (j+1) (by omega))
    have s := sq_lerp (x := y) up
    have b := bump_le (X.r j) (X.r (j+1)) y
    rw [co_def]
    change lerp _ (fp28 (c j)) (fp28 (c (j+1))) ≤ _
    unfold lerp at m s ⊢
    linarith only [m,s,b,wd]

/-! ## two axes -/
theorem curved_frac {m n s a b C : ℝ} (a0 : 0 < a) (ab : a < b) (C0 : 0 ≤ C) (h : 2*m ≤ C*a^3) :
    Curved (fun y => m/y + n*y + s) a b C := by
  intro t ht
  have t0 := a0.trans_le ht.1
  have b0 := a0.trans ab
  have e : lerp (T31.Face.pos a b t) (m/a+n*a+s) (m/b+n*b+s) = m/t+n*t+s + 2*m*bump a b t/(a*b*t) := by
    have : b-a ≠ 0 := (sub_pos.mpr ab).ne'
    unfold lerp T31.Face.pos bump
    field_simp
    ring
  dsimp only
  rw [e]
  have k : 2*m*bump a b t/(a*b*t) ≤ C*bump a b t := by
    rw [div_le_iff₀ (by positivity)]
    have g : a^3 ≤ a*b*t := by
      calc a^3 = a*a*a := by ring
        _ ≤ a*b*t := mul_le_mul (mul_le_mul_of_nonneg_left ab.le a0.le) ht.1 a0.le (by positivity)
    have := mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left g C0)) (bump_nonneg ht)
    linarith only [this]
  linarith only [k]

/-- all pairs of nodes: `P ≤ 2^28/(2 y z)` minus fee and `Q ≥ 2^28 (1+(y^2+z^2-κ)/(2 y z))` plus fee; `K = κ` in units. -/
def pqChk (Y Z : AxG) (wy wz K : ℕ) (P Q : ℕ → ℕ → ℕ) : Bool :=
  all9 fun j => bindN (Y.n j) fun y => bindN (Y.n (Nat.pred j)) fun b => all9 fun k => bindN (Z.n k) fun z =>
  bindN (Z.n (Nat.pred k)) fun c => bindN (Nat.mul y z) fun yz => bindN (Nat.mul (Nat.mul b c) (Nat.mul (Nat.mul b c) (Nat.mul b c))) fun D =>
  bindN (Nat.mul (Nat.mul wy c) (Nat.mul wy c)) fun F => bindN (Nat.mul (Nat.mul wz b) (Nat.mul wz b)) fun G =>
  Nat.ble (Nat.mul (Nat.add (Nat.mul (P j k) (Nat.mul 8 D)) (Nat.mul 2684354560000000000000000000000 (Nat.add F G))) yz)
    (Nat.mul 10737418240000000000000000000000 D) &&
  Nat.ble (Nat.mul 268435456 (Nat.add (Nat.mul (Nat.mul 4 D) (Nat.sub (Nat.mul (Nat.add y z) (Nat.add y z)) K))
      (Nat.mul yz (Nat.add (Nat.mul (Nat.sub K (Nat.mul c c)) F) (Nat.mul (Nat.sub K (Nat.mul b b)) G)))))
    (Nat.mul (Nat.mul (Q j k) (Nat.mul 8 D)) yz)

/-- the real content of one pair -/
structure PairOK (y z b c wy wz κ P Q : ℝ) : Prop where
  P : P + (1/(b^3*c)*(wy^2/8) + 1/(c^3*b)*(wz^2/8)) ≤ 1/(2*y*z)
  Q : 1+(y^2+z^2-κ)/(2*y*z) + (max (κ-c^2) 0/(c*b^3)*(wy^2/8) + max (κ-b^2) 0/(b*c^3)*(wz^2/8)) ≤ Q

theorem pair_of {y z b c wy wz K p q : ℕ} (y0 : 0<y) (z0 : 0<z) (b0 : 0<b) (c0 : 0<c)
    (h1 : (p*(8*((b*c)*((b*c)*(b*c)))) + 2684354560000000000000000000000*((wy*c)*(wy*c)+(wz*b)*(wz*b)))*(y*z) ≤
      10737418240000000000000000000000*((b*c)*((b*c)*(b*c))))
    (h2 : 268435456*(4*((b*c)*((b*c)*(b*c)))*((y+z)*(y+z)-K)+(y*z)*((K-c*c)*((wy*c)*(wy*c))+(K-b*b)*((wz*b)*(wz*b)))) ≤
      q*(8*((b*c)*((b*c)*(b*c))))*(y*z)) :
    PairOK ((y:ℝ)/scale) ((z:ℝ)/scale) ((b:ℝ)/scale) ((c:ℝ)/scale) ((wy:ℝ)/scale) ((wz:ℝ)/scale) ((K:ℝ)/scale^2) (fp28 p) (fp28 q) := by
  have s0 := scale_pos
  have s2 : (scale:ℝ)^2 = 10^22 := by rw [scale_eq];norm_num
  have y0 : (0:ℝ) < y := by exact_mod_cast y0
  have z0 : (0:ℝ) < z := by exact_mod_cast z0
  have b0 : (0:ℝ) < b := by exact_mod_cast b0
  have c0 : (0:ℝ) < c := by exact_mod_cast c0
  have h1 : (((p*(8*((b*c)*((b*c)*(b*c)))) + 2684354560000000000000000000000*((wy*c)*(wy*c)+(wz*b)*(wz*b)))*(y*z) :ℕ):ℝ) ≤
      ((10737418240000000000000000000000*((b*c)*((b*c)*(b*c))):ℕ):ℝ) := by exact_mod_cast h1
  have h2 : ((268435456*(4*((b*c)*((b*c)*(b*c)))*((y+z)*(y+z)-K)+(y*z)*((K-c*c)*((wy*c)*(wy*c))+(K-b*b)*((wz*b)*(wz*b)))):ℕ):ℝ) ≤
      ((q*(8*((b*c)*((b*c)*(b*c))))*(y*z):ℕ):ℝ) := by exact_mod_cast h2
  constructor
  · push_cast at h1
    unfold fp28
    have e : (p:ℝ)/2^28 + (1/(((b:ℝ)/scale)^3*((c:ℝ)/scale))*(((wy:ℝ)/scale)^2/8) + 1/(((c:ℝ)/scale)^3*((b:ℝ)/scale))*(((wz:ℝ)/scale)^2/8))
        = ((p*(8*(b*c)^3)+2^28*scale^2*((wy*c)^2+(wz*b)^2))*(y*z))/(2^28*8*(b*c)^3*(y*z)) := by
      field_simp
    have f : 1/(2*((y:ℝ)/scale)*((z:ℝ)/scale)) = (2^28*scale^2*4*(b*c)^3)/(2^28*8*(b*c)^3*(y*z)) := by
      field_simp;norm_num
    rw [e,f]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [s2]
    norm_num
    linarith only [h1]
  · have m1 := monus_ge ((y+z)*(y+z)) K
    have m2 : ∀ x : ℕ, max ((K:ℝ)-x) 0 ≤ ((K-x:ℕ):ℝ) := fun x => max_le (monus_ge _ _) (nn _)
    have m3 := m2 (c*c)
    have m4 := m2 (b*b)
    change _ ≤ (((y+z)*(y+z)-K:ℕ):ℝ) at m1
    push_cast at h2 m1 m3 m4
    generalize (((y+z)*(y+z)-K:ℕ):ℝ) = M1 at *
    generalize ((K-c*c:ℕ):ℝ) = M3 at *
    generalize ((K-b*b:ℕ):ℝ) = M4 at *
    unfold fp28
    have r1 : max ((K:ℝ)/scale^2-((c:ℝ)/scale)^2) 0 = max ((K:ℝ)-c*c) 0/scale^2 := by
      rw [show (K:ℝ)/scale^2-((c:ℝ)/scale)^2 = ((K:ℝ)-c*c)/scale^2 by field_simp]
      nth_rewrite 1 [← zero_div (scale^2)]
      exact (max_div_div_right (by positivity) _ _)
    have r2 : max ((K:ℝ)/scale^2-((b:ℝ)/scale)^2) 0 = max ((K:ℝ)-b*b) 0/scale^2 := by
      rw [show (K:ℝ)/scale^2-((b:ℝ)/scale)^2 = ((K:ℝ)-b*b)/scale^2 by field_simp]
      nth_rewrite 1 [← zero_div (scale^2)]
      exact (max_div_div_right (by positivity) _ _)
    rw [r1,r2]
    generalize max ((K:ℝ)-c*c) 0 = N3 at *
    generalize max ((K:ℝ)-b*b) 0 = N4 at *
    have e : 1+(((y:ℝ)/scale)^2+((z:ℝ)/scale)^2-(K:ℝ)/scale^2)/(2*((y:ℝ)/scale)*((z:ℝ)/scale)) +
        (N3/scale^2/(((c:ℝ)/scale)*((b:ℝ)/scale)^3)*(((wy:ℝ)/scale)^2/8) + N4/scale^2/(((b:ℝ)/scale)*((c:ℝ)/scale)^3)*(((wz:ℝ)/scale)^2/8))
        = (2^28*(4*(b*c)^3*((y+z)*(y+z)-K)+(y*z)*(N3*(wy*c)^2+N4*(wz*b)^2)))/(2^28*8*(b*c)^3*(y*z)) := by
      field_simp;ring
    have f : (q:ℝ)/2^28 = (q*(8*(b*c)^3)*(y*z))/(2^28*8*(b*c)^3*(y*z)) := by field_simp
    rw [e,f]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have a1 := mul_le_mul_of_nonneg_left m1 (show (0:ℝ) ≤ 4*(b*c)^3 by positivity)
    have a3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m3 (show (0:ℝ) ≤ (wy*c)^2 by positivity)) (mul_pos y0 z0).le
    have a4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m4 (show (0:ℝ) ≤ (wz*b)^2 by positivity)) (mul_pos y0 z0).le
    norm_num
    linarith only [h2,a1,a3,a4]

theorem pqChk_ok (hy : AxR d l B Y wm W dt) (hz : AxR d l B' Z wm' W' dt') {K : ℕ} {P Q : ℕ → ℕ → ℕ}
    (t : pqChk Y Z wm wm' K P Q = true) {j k : ℕ} (hj : j<8) (hk : k<8) (qj : 8*B+j < 22*2^l) (qk : 8*B'+k < 22*2^l)
    {y z : ℝ} (my : y ∈ Set.Icc (Y.r j) (Y.r (j+1))) (mz : z ∈ Set.Icc (Z.r k) (Z.r (k+1))) :
    mean2 (T31.Face.pos (Y.r j) (Y.r (j+1)) y) (T31.Face.pos (Z.r k) (Z.r (k+1)) z) (fun j k => fp28 (P j k)) j k ≤ 1/(2*y*z) ∧
    1+(y^2+z^2-(K:ℝ)/scale^2)/(2*y*z) ≤
      mean2 (T31.Face.pos (Y.r j) (Y.r (j+1)) y) (T31.Face.pos (Z.r k) (Z.r (k+1)) z) (fun j k => fp28 (Q j k)) j k := by
  have s0 := scale_pos
  have upy : Y.r j < Y.r (j+1) := div_lt_div_of_pos_right (by exact_mod_cast (hy.step j hj qj).1) scale_pos
  have upz : Z.r k < Z.r (k+1) := div_lt_div_of_pos_right (by exact_mod_cast (hz.step k hk qk).1) scale_pos
  have by0 : 0 < Y.r j := div_pos (by have := (hy.rng j (by omega) qj.le).1;exact_mod_cast (show 0 < Y.n j by omega)) s0
  have bz0 : 0 < Z.r k := div_pos (by have := (hz.rng k (by omega) qk.le).1;exact_mod_cast (show 0 < Z.n k by omega)) s0
  have wd {X : AxG} {B wm W dt : ℕ} (h : AxR d l B X wm W dt) {i : ℕ} (hi : i<8) (q : 8*B+i < 22*2^l) :
      (X.r (i+1)-X.r i)^2/8 ≤ ((wm:ℝ)/scale)^2/8 := by
    have s := h.step i hi q
    have a : (X.n (i+1):ℝ)-X.n i ≤ wm := by have : (X.n (i+1):ℝ) ≤ ((X.n i+wm:ℕ):ℝ) := by exact_mod_cast s.2
                                            push_cast at this;linarith only [this]
    have b : 0 ≤ X.r (i+1)-X.r i := by
      have : (X.n i:ℝ) ≤ X.n (i+1) := by exact_mod_cast s.1.le
      unfold AxG.r;rw [← sub_div];exact div_nonneg (by linarith only [this]) s0.le
    have e : X.r (i+1)-X.r i ≤ (wm:ℝ)/scale := by unfold AxG.r;rw [← sub_div];exact div_le_div_of_nonneg_right a scale_pos.le
    linarith only [pow_le_pow_left₀ b e 2]
  have wy := wd hy hj qj
  have wz := wd hz hk qk
  -- the corners
  have pt (p q : ℕ) (hp : p=j ∨ p=j+1) (hq : q=k ∨ q=k+1) : ∃ b c : ℝ, 0 < b ∧ b ≤ Y.r j ∧ 0 < c ∧ c ≤ Z.r k ∧
      0 < Y.r p ∧ 0 < Z.r q ∧
      PairOK (Y.r p) (Z.r q) b c ((wm:ℝ)/scale) ((wm':ℝ)/scale) ((K:ℝ)/scale^2) (fp28 (P p q)) (fp28 (Q p q)) := by
    unfold pqChk at t
    have h := all9_ok t p (by omega)
    try dsimp only at h
    rw [bindN_eq,bindN_eq] at h
    have h := all9_ok h q (by omega)
    try dsimp only at h
    rw [bindN_eq,bindN_eq,bindN_eq,bindN_eq,bindN_eq,bindN_eq,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
    have r1 := (hy.rng p (by omega) (by omega)).1
    have r2 := (hz.rng q (by omega) (by omega)).1
    have r3 := (hy.rng (Nat.pred p) (by rw [Nat.pred_eq_sub_one];omega) (by rw [Nat.pred_eq_sub_one];omega)).1
    have r4 := (hz.rng (Nat.pred q) (by rw [Nat.pred_eq_sub_one];omega) (by rw [Nat.pred_eq_sub_one];omega)).1
    have m1 : Y.n (Nat.pred p) ≤ Y.n j := by
      have := hy.mono (i := Nat.pred p) (s := j-Nat.pred p) (by rw [Nat.pred_eq_sub_one];omega) (by rw [Nat.pred_eq_sub_one];omega)
      rwa [show Nat.pred p+(j-Nat.pred p) = j by rw [Nat.pred_eq_sub_one];omega] at this
    have m2 : Z.n (Nat.pred q) ≤ Z.n k := by
      have := hz.mono (i := Nat.pred q) (s := k-Nat.pred q) (by rw [Nat.pred_eq_sub_one];omega) (by rw [Nat.pred_eq_sub_one];omega)
      rwa [show Nat.pred q+(k-Nat.pred q) = k by rw [Nat.pred_eq_sub_one];omega] at this
    have ps {n : ℕ} (h : 51900000000 ≤ n) : 0 < (n:ℝ)/scale := div_pos (by exact_mod_cast (show 0<n by omega)) s0
    refine ⟨(Y.n (Nat.pred p):ℝ)/scale,(Z.n (Nat.pred q):ℝ)/scale,ps r3,div_le_div_of_nonneg_right (by exact_mod_cast m1) s0.le,
      ps r4,div_le_div_of_nonneg_right (by exact_mod_cast m2) s0.le,ps r1,ps r2,?_⟩
    exact pair_of (by omega) (by omega) (by omega) (by omega) h.1 h.2
  have flat (c a b : ℝ) : Curved (fun _ => c) a b 0 := fun t _ => by dsimp only;rw [lerp_same];linarith
  have ix : (0:ℝ) ∈ Set.Icc ((fun n : ℕ => (n:ℝ)) 0) ((fun n : ℕ => (n:ℝ)) (0+1)) := by simp
  have lx : (fun n : ℕ => (n:ℝ)) 0 < (fun n : ℕ => (n:ℝ)) (0+1) := by simp
  have redu (G : ℕ → ℕ → ℝ) (p q r : ℝ) (i : ℕ) : lerp3 p q r (fun _ j k => G j k) i j k = mean2 q r G j k := by
    simp only [lerp3,lerp_same,mean2]
  have powle {a b : ℝ} (h : 0 < a) (k : a ≤ b) : a^3 ≤ b^3 := pow_le_pow_left₀ h.le k 3
  have w1 : 0 ≤ ((wm:ℝ)/scale)^2/8 := by positivity
  have w2 : 0 ≤ ((wm':ℝ)/scale)^2/8 := by positivity
  constructor
  · have low := cell_low (A := fun n => (n:ℝ)) (B := Y.r) (C := Z.r) (i := 0) (j := j) (k := k)
      (f := fun _ y z => 1/(2*y*z)) (V := fun _ j k => fp28 (P j k)) (a := 0) (b := 1/((Y.r j)^3*Z.r k)) (c := 1/((Z.r k)^3*Y.r j))
      (e := 1/((Y.r j)^3*Z.r k)*(((wm:ℝ)/scale)^2/8) + 1/((Z.r k)^3*Y.r j)*(((wm':ℝ)/scale)^2/8)) ix my mz lx upy upz
      (fun y _ z _ => flat _ _ _)
      (fun x _ z hz => by
        have z0 := bz0.trans_le hz.1
        have h := curved_frac (m := 1/(2*z)) (n := 0) (s := 0) (C := 1/((Y.r j)^3*Z.r k)) by0 upy (by positivity) (by
          rw [show 2*(1/(2*z)) = 1/z by field_simp,show 1/((Y.r j)^3*Z.r k)*(Y.r j)^3 = 1/Z.r k by field_simp]
          exact one_div_le_one_div_of_le bz0 hz.1)
        refine Eq.mp (congrArg (fun f => Curved f _ _ _) (funext fun y => ?_)) h
        rw [zero_mul,add_zero,add_zero,div_div];congr 1;ring)
      (fun x _ y hy => by
        have y0 := by0.trans_le hy.1
        have h := curved_frac (m := 1/(2*y)) (n := 0) (s := 0) (C := 1/((Z.r k)^3*Y.r j)) bz0 upz (by positivity) (by
          rw [show 2*(1/(2*y)) = 1/y by field_simp,show 1/((Z.r k)^3*Y.r j)*(Z.r k)^3 = 1/Y.r j by field_simp]
          exact one_div_le_one_div_of_le by0 hy.1)
        refine Eq.mp (congrArg (fun f => Curved f _ _ _) (funext fun y => ?_)) h
        rw [zero_mul,add_zero,add_zero,div_div])
      le_rfl (by positivity) (by positivity)
      (by rw [zero_mul,zero_add];exact add_le_add (mul_le_mul_of_nonneg_left wy (by positivity)) (mul_le_mul_of_nonneg_left wz (by positivity)))
      (fun o p q _ hp hq => by
        obtain ⟨b,c,b0,b1,c0,c1,y0,z0,h⟩ := pt p q hp hq
        try dsimp only
        refine le_trans (add_le_add_right (add_le_add ?_ ?_) _) h.P
        · refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) ?_) w1
          exact mul_le_mul (powle b0 b1) c1 c0.le (by positivity)
        · refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) ?_) w2
          exact mul_le_mul (powle c0 c1) b1 b0.le (by positivity))
    rwa [redu] at low
  · generalize hκ : (K:ℝ)/scale^2 = κ at *
    have frac {z c : ℝ} (c0 : 0 < c) (h : c ≤ z) : (κ-z^2)/z ≤ max (κ-c^2) 0/c := by
      have z0 := c0.trans_le h
      rcases le_total κ (z^2) with u|u
      · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) z0.le).trans (div_nonneg (le_max_right _ _) c0.le)
      · refine div_le_div₀ (le_max_right _ _) (le_trans ?_ (le_max_left _ _)) c0 h
        have := pow_le_pow_left₀ c0.le h 2
        linarith only [this]
    have low := cell_low (A := fun n => (n:ℝ)) (B := Y.r) (C := Z.r) (i := 0) (j := j) (k := k)
      (f := fun _ y z => -(1+(y^2+z^2-κ)/(2*y*z))) (V := fun _ j k => -1*fp28 (Q j k)) (a := 0)
      (b := max (κ-(Z.r k)^2) 0/(Z.r k*(Y.r j)^3)) (c := max (κ-(Y.r j)^2) 0/(Y.r j*(Z.r k)^3))
      (e := max (κ-(Z.r k)^2) 0/(Z.r k*(Y.r j)^3)*(((wm:ℝ)/scale)^2/8) + max (κ-(Y.r j)^2) 0/(Y.r j*(Z.r k)^3)*(((wm':ℝ)/scale)^2/8))
      ix my mz lx upy upz (fun y _ z _ => flat _ _ _)
      (fun x _ z hz => by
        have z0 := bz0.trans_le hz.1
        have h := curved_frac (m := (κ-z^2)/(2*z)) (n := -(1/(2*z))) (s := -1) (C := max (κ-(Z.r k)^2) 0/(Z.r k*(Y.r j)^3)) by0 upy
          (div_nonneg (le_max_right _ _) (by positivity)) (by
          rw [show 2*((κ-z^2)/(2*z)) = (κ-z^2)/z by field_simp,
            show max (κ-(Z.r k)^2) 0/(Z.r k*(Y.r j)^3)*(Y.r j)^3 = max (κ-(Z.r k)^2) 0/Z.r k by field_simp]
          exact frac bz0 hz.1)
        intro t ht
        have t0 := by0.trans_le ht.1
        have ne : 0 < Y.r (j+1) := by0.trans upy
        have E (y : ℝ) (y0 : 0 < y) : -(1+(y^2+z^2-κ)/(2*y*z)) = (κ-z^2)/(2*z)/y + -(1/(2*z))*y + -1 := by field_simp;ring
        have := h t ht
        dsimp only at this ⊢
        rw [E _ by0,E _ ne,E _ t0];exact this)
      (fun x _ y hy => by
        have y0 := by0.trans_le hy.1
        have h := curved_frac (m := (κ-y^2)/(2*y)) (n := -(1/(2*y))) (s := -1) (C := max (κ-(Y.r j)^2) 0/(Y.r j*(Z.r k)^3)) bz0 upz
          (div_nonneg (le_max_right _ _) (by positivity)) (by
          rw [show 2*((κ-y^2)/(2*y)) = (κ-y^2)/y by field_simp,
            show max (κ-(Y.r j)^2) 0/(Y.r j*(Z.r k)^3)*(Z.r k)^3 = max (κ-(Y.r j)^2) 0/Y.r j by field_simp]
          exact frac by0 hy.1)
        intro t ht
        have t0 := bz0.trans_le ht.1
        have ne : 0 < Z.r (k+1) := bz0.trans upz
        have E (z : ℝ) (z0 : 0 < z) : -(1+(y^2+z^2-κ)/(2*y*z)) = (κ-y^2)/(2*y)/z + -(1/(2*y))*z + -1 := by field_simp;ring
        have := h t ht
        dsimp only at this ⊢
        rw [E _ bz0,E _ ne,E _ t0];exact this)
      le_rfl (div_nonneg (le_max_right _ _) (by positivity)) (div_nonneg (le_max_right _ _) (by positivity))
      (by rw [zero_mul,zero_add]
          exact add_le_add (mul_le_mul_of_nonneg_left wy (div_nonneg (le_max_right _ _) (by positivity)))
            (mul_le_mul_of_nonneg_left wz (div_nonneg (le_max_right _ _) (by positivity))))
      (fun o p q _ hp hq => by
        obtain ⟨b,c,b0,b1,c0,c1,y0,z0,h⟩ := pt p q hp hq
        have h := h.Q
        try dsimp only
        have g1 : max (κ-(Z.r k)^2) 0/(Z.r k*(Y.r j)^3) ≤ max (κ-c^2) 0/(c*b^3) := by
          refine div_le_div₀ (le_max_right _ _) (max_le_max_right 0 ?_) (by positivity) (mul_le_mul c1 (powle b0 b1) (by positivity) bz0.le)
          have := pow_le_pow_left₀ c0.le c1 2
          linarith only [this]
        have g2 : max (κ-(Y.r j)^2) 0/(Y.r j*(Z.r k)^3) ≤ max (κ-b^2) 0/(b*c^3) := by
          refine div_le_div₀ (le_max_right _ _) (max_le_max_right 0 ?_) (by positivity) (mul_le_mul b1 (powle c0 c1) (by positivity) by0.le)
          have := pow_le_pow_left₀ b0.le b1 2
          linarith only [this]
        have i1 := mul_le_mul_of_nonneg_right g1 w1
        have i2 := mul_le_mul_of_nonneg_right g2 w2
        linarith only [h,i1,i2])
    have r := redu (fun j k => -1*fp28 (Q j k)) (T31.Face.pos (0:ℝ) (0+1) 0) (T31.Face.pos (Y.r j) (Y.r (j+1)) y) (T31.Face.pos (Z.r k) (Z.r (k+1)) z) 0
    have r' : mean2 (T31.Face.pos (Y.r j) (Y.r (j+1)) y) (T31.Face.pos (Z.r k) (Z.r (k+1)) z) (fun j k => -1*fp28 (Q j k)) j k =
        -mean2 (T31.Face.pos (Y.r j) (Y.r (j+1)) y) (T31.Face.pos (Z.r k) (Z.r (k+1)) z) (fun j k => fp28 (Q j k)) j k := by
      simp only [mean2,lerp];ring
    rw [redu,r'] at low
    linarith only [low]

end
end T31.Node
