module
public import T31.GeoCos10
@[expose] public section
/-! # Lower bounds of the angles and bounds of `D` at the nodes
Cosines are integers over `U = 2*10^22`; angles and `D` are integers over `2^34`. `cos` is replaced by its Taylor
polynomial of degree 18, evaluated exactly (`KC9 = 18! * 2^612`). -/
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face CaseGeometry
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option linter.all false
set_option exponentiation.threshold 1000

/-- `θ 2^-34` is at most the angle whose cosine is `(P-Q)/sqrt S` -/
def angChk (θ P Q S : ℕ) : Bool :=
  Nat.beq θ 0 || (Nat.ble θ 51539607552 && bindN (Nat.mul θ θ) fun V => bindN (Nat.mul V (cosH V)) fun B =>
    bif Nat.ble Q P then Nat.ble B KC9 &&
      Nat.ble (Nat.mul (Nat.pow (Nat.sub P Q) 2) KCC) (Nat.mul (Nat.pow (Nat.sub KC9 B) 2) S)
    else Nat.ble B KC9 ||
      Nat.ble (Nat.mul (Nat.pow (Nat.sub B KC9) 2) S) (Nat.mul (Nat.pow (Nat.sub Q P) 2) KCC))

theorem angle_nn (x y z : ℝ) : 0 ≤ angle x y z := Real.arccos_nonneg _

theorem angChk_ok {θ P Q S : ℕ} {x y z u : ℝ} (hu : 0 < u) (hy : y^2 < 1) (hz : z^2 < 1)
    (hP : (P:ℝ) = x*u^2) (hQ : (Q:ℝ) = y*z*u^2) (hS : (S:ℝ) = (1-y^2)*(1-z^2)*u^4)
    (h : angChk θ P Q S = true) : (θ:ℝ)/2^34 ≤ angle x y z := by
  unfold angChk at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.eq_of_beq_eq_true h];simpa using angle_nn x y z
  rw [Bool.and_eq_true,bindN_eq,bindN_eq,Nat.ble_eq] at h
  obtain ⟨h1,h⟩ := h
  have hV : θ*θ ≤ 9*2^68 := (Nat.mul_le_mul h1 h1).trans (by norm_num)
  have c := cos_int hV
  have t0 : (0:ℝ) ≤ (θ:ℝ)/2^34 := by positivity
  have t1 : (θ:ℝ)/2^34 ≤ Real.pi := by
    have : (θ:ℝ) ≤ 51539607552 := by exact_mod_cast h1
    have : (θ:ℝ)/2^34 ≤ 3 := by rw [div_le_iff₀ (by positivity)];linarith
    exact this.trans Real.pi_gt_three.le
  have K0 : (0:ℝ) < KC9 := by unfold KC9;norm_num
  have KK : (KCC:ℝ) = (KC9:ℝ)^2 := by unfold KCC KC9;norm_num
  change (bif Nat.ble Q P then Nat.ble (θ*θ*cosH (θ*θ)) KC9 && Nat.ble ((P-Q)^2*KCC) ((KC9-θ*θ*cosH (θ*θ))^2*S)
    else Nat.ble (θ*θ*cosH (θ*θ)) KC9 || Nat.ble ((θ*θ*cosH (θ*θ)-KC9)^2*S) ((Q-P)^2*KCC)) = true at h
  rw [← Nat.cast_mul] at c
  generalize θ*θ*cosH (θ*θ) = B at *
  have hw := cos_lower10 t0
  generalize cosT 10 ((θ:ℝ)/2^34) = w at *
  have u4 : (0:ℝ) < u^4 := by positivity
  have cancel {a b : ℝ} (e : a*(u^4*(KC9:ℝ)^2) ≤ b*(u^4*(KC9:ℝ)^2)) : a ≤ b := le_of_mul_le_mul_right e (by positivity)
  have pos (e : B ≤ KC9) : 0 ≤ w := by
    have : (B:ℝ) ≤ KC9 := by exact_mod_cast e
    exact le_of_mul_le_mul_right (by rw [zero_mul,c];linarith) K0
  apply angle_lower hy hz t0 t1 hw
  cases q : Nat.ble Q P with
  | true =>
    simp only [q,cond_true,Bool.and_eq_true,Nat.ble_eq] at h
    have q := Nat.ble_eq.mp q
    refine .inl ⟨pos h.1,.inr (cancel ?_)⟩
    have m := (Nat.cast_le (α := ℝ)).mpr h.2
    push_cast [Nat.cast_sub q,Nat.cast_sub h.1] at m
    rw [KK,← c,hP,hQ,hS] at m
    linarith only [m]
  | false =>
    have q : P ≤ Q := by
      by_contra e
      rw [Nat.ble_eq.mpr (by omega : Q ≤ P)] at q
      exact Bool.noConfusion q
    have n : x - y*z ≤ 0 := by
      have m := (Nat.cast_le (α := ℝ)).mpr q
      rw [hP,hQ] at m
      have := le_of_mul_le_mul_right m (by positivity)
      linarith
    simp only [show Nat.ble Q P = false from ‹_›,cond_false,Bool.or_eq_true,Nat.ble_eq] at h
    rcases Nat.le_total B KC9 with b | b
    · exact .inl ⟨pos b,.inl n⟩
    rcases h with h | h
    · exact .inl ⟨pos h,.inl n⟩
    refine .inr ⟨n,cancel ?_⟩
    have m := (Nat.cast_le (α := ℝ)).mpr h
    push_cast [Nat.cast_sub q,Nat.cast_sub b] at m
    have e : (B:ℝ) - KC9 = -(w*KC9) := by linarith only [c]
    rw [KK,e,hP,hQ,hS] at m
    linarith only [m]

/-! ## The node test
`P1 Q1` : `x u^2`, `y z u^2` ; `S1` : `(1-y^2)(1-z^2) u^4`, and so on for the other two orders. -/
/-- `θ <= 2^34 D <= θ+1`, `n = |P-Q|` -/
def detTest (u4 θ n S : ℕ) : Bool := bindN (Nat.shiftLeft (Nat.pow n 2) 68) fun N => bindN (Nat.shiftLeft S 68) fun S' =>
  (Nat.beq θ 0 || Nat.ble (Nat.add (Nat.mul (Nat.pow θ 2) u4) N) S') &&
    Nat.ble S' (Nat.add (Nat.mul (Nat.pow (Nat.add θ 1) 2) u4) N)
def detChk (θ n S : ℕ) : Bool := detTest U4 θ n S

theorem det_lower {θ g u : ℝ} (u0 : 0 < u) (h : θ^2*u ≤ g*u*2^68) : θ/2^34 ≤ Real.sqrt g := by
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right (by linarith only [h]) u0
theorem det_upper {θ g u : ℝ} (u0 : 0 < u) (h : g*u*2^68 ≤ (θ+1)^2*u) (t : 0 ≤ θ) : Real.sqrt g ≤ (θ+1)/2^34 := by
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right (by linarith only [h]) u0

theorem detTest_ok {u4 θ P Q S : ℕ} {r y z u : ℝ} (u0 : 0 < u) (hu : (u4:ℝ) = u^4) (hP : (P:ℝ) = co r*u^2)
    (hQ : (Q:ℝ) = co y*co z*u^2) (hS : (S:ℝ) = (1-co y^2)*(1-co z^2)*u^4)
    (h : detTest u4 θ (Nat.add (Nat.sub P Q) (Nat.sub Q P)) S = true) :
    (θ:ℝ)/2^34 ≤ detR r y z ∧ detR r y z ≤ (θ+1)/2^34 := by
  unfold detTest at h
  rw [bindN_eq,bindN_eq,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.ble_eq] at h
  obtain ⟨h1,h2⟩ := h
  have u1 : (0:ℝ) < u^4 := by positivity
  have n : ((Nat.add (Nat.sub P Q) (Nat.sub Q P) : ℕ):ℝ)^2 = (co r-co y*co z)^2*u^4 := by
    change (((P-Q)+(Q-P) : ℕ):ℝ)^2 = _
    rcases Nat.le_total P Q with p | p
    · rw [Nat.sub_eq_zero_of_le p,zero_add,Nat.cast_sub p,hP,hQ];ring
    · rw [Nat.sub_eq_zero_of_le p,add_zero,Nat.cast_sub p,hP,hQ];ring
  generalize Nat.add (Nat.sub P Q) (Nat.sub Q P) = m at *
  have g : Lane.gram r y z*u^4 = S - (co r-co y*co z)^2*u^4 := by rw [gram_dq,hS];unfold dq;ring
  have w1 : ((Nat.shiftLeft (Nat.pow m 2) 68 : ℕ):ℝ) = (co r-co y*co z)^2*u^4*2^68 := by
    rw [show Nat.shiftLeft (Nat.pow m 2) 68 = m^2*2^68 from Nat.shiftLeft_eq ..,Nat.cast_mul,Nat.cast_pow,n]
    norm_num
  have w2 : ((Nat.shiftLeft S 68 : ℕ):ℝ) = S*2^68 := by
    rw [show Nat.shiftLeft S 68 = S*2^68 from Nat.shiftLeft_eq ..,Nat.cast_mul];norm_num
  have add (a b : ℕ) : ((Nat.add a b : ℕ):ℝ) = a+b := Nat.cast_add ..
  have mul (a b : ℕ) : ((Nat.mul a b : ℕ):ℝ) = a*b := Nat.cast_mul ..
  have pow (a : ℕ) : ((Nat.pow a 2 : ℕ):ℝ) = (a:ℝ)^2 := Nat.cast_pow ..
  constructor
  · rcases h1 with h1 | h1
    · rw [Nat.eq_of_beq_eq_true h1,Nat.cast_zero,zero_div];exact Real.sqrt_nonneg _
    have k := (Nat.cast_le (α := ℝ)).mpr h1
    rw [add,mul,pow,w1,w2,hu] at k
    refine det_lower u1 ?_
    rw [g];linarith only [k]
  · have k := (Nat.cast_le (α := ℝ)).mpr h2
    rw [add,mul,pow,add,w1,w2,hu,Nat.cast_one] at k
    refine det_upper u1 ?_ (Nat.cast_nonneg _)
    rw [g];linarith only [k]

theorem U4_eq : (U4:ℝ) = UU^4 := by unfold U4 UU;norm_num
theorem UU_pos : 0 < UU := by unfold UU;norm_num

end
end T31.Node
