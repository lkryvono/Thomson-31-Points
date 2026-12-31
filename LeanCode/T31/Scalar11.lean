module
public import T31.Rat11
@[expose] public section
noncomputable section
namespace T31.Node.Red
open T31.One Lane Lane.Fix Cert T31.Face Est Record Node10
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
structure Frac (a b : ℕ) (u : ℝ) : Prop where
  pos : 0 < (b:ℝ)
  eq : u*b = a
def delta (r : ℕ) := 4*D*D-r*r
structure Point (r : ℕ) (x : ℝ) : Prop where
  pos : 0 < x
  lim : 0 < 4-x^2
  eq : x*scale = r
  det : (Real.sqrt (4-x^2) *scale)^2 = delta r
variable {a b c d r y h : ℕ} {u v x : ℝ}
theorem point (p : 0<r) (g : r<2*D) : Point r (r/scale) := by
  have ps : 0 < scale := by norm_num [scale]
  have z : (r:ℝ)<2*scale := by rw [← d_cast];exact_mod_cast g
  have t : 0 < (r:ℝ)/scale := by positivity
  have f : (r:ℝ)/scale < 2 := (div_lt_iff₀ ps).mpr z
  have l : 0 < 4-((r:ℝ)/scale)^2 := by nlinarith
  refine ⟨t,l,div_mul_cancel₀ _ ps.ne',?_⟩
  have m : r*r ≤ 4*D*D := by nlinarith
  rw [mul_pow,Real.sq_sqrt l.le,delta,Nat.cast_sub m]
  push_cast
  rw [d_cast]
  field_simp
theorem Frac.mul (p : Frac a b u) (f : Frac c d v) : Frac (a*c) (b*d) (u*v) :=
  ⟨by rw [Nat.cast_mul];exact mul_pos p.pos f.pos,by rw [Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm,p.eq,f.eq]⟩
theorem Frac.pow (p : Frac a b u) (i : ℕ) : Frac (a^i) (b^i) (u^i) :=
  ⟨by rw [Nat.cast_pow];exact pow_pos p.pos i,by rw [Nat.cast_pow,Nat.cast_pow,←mul_pow,p.eq]⟩
theorem Frac.val (p : Frac a b u) (k : near y (q*a) b = true) : Err y (Q*u) 1 :=
  near_ok k p.pos (by rw [Nat.cast_mul,q_cast,mul_assoc,p.eq])
theorem Frac.recR (p : Frac a b u) (w : Point r x) (k : near y (q*D*a) (r*b) = true) :
    Err y (Q/x*u) 1 := by
  have xp := w.pos
  refine near_ok k ?_ ?_ <;> push_cast <;> rw [←w.eq]
  · exact mul_pos (mul_pos xp (by norm_num [scale])) p.pos
  rw [q_cast,d_cast,←p.eq]
  field_simp
theorem Frac.recQ (p : Frac a b u) (w : Point r x)
    (k : nearRad y (q*D*a) (delta r*b*b) = true) : Err y (Q/Real.sqrt (4-x^2)*u) 1 := by
  have sp := Real.sqrt_pos.mpr w.lim
  have dp : 0 < scale := by norm_num [scale]
  refine rad_ok (z:=Real.sqrt (4-x^2)*scale*b) k (mul_pos (by positivity) p.pos) ?_ ?_ <;> push_cast
  · rw [← w.det];ring
  rw [q_cast,d_cast,←p.eq]
  field_simp
theorem Frac.recS (p : Frac a b u) (w : Point r x)
    (k : nearRad y (q*D*D*a) (delta r*b*b*r*r) = true) : Err y (Q/(x*Real.sqrt (4-x^2))*u) 1 := by
  have sp := Real.sqrt_pos.mpr w.lim
  have xp := w.pos
  have dp : 0 < scale := by norm_num [scale]
  refine rad_ok (z:=Real.sqrt (4-x^2)*scale*b*(x*scale)) k
    (mul_pos (mul_pos (by positivity) p.pos) (by positivity)) ?_ ?_ <;> push_cast
  · rw [← w.det,←w.eq];ring
  rw [q_cast,d_cast,←p.eq]
  field_simp
def floorOK (y r h a b : ℕ) := Nat.ble (y*D*D*b+q*h*h*a) (q*r*r*a)
theorem Frac.lower (p : Frac a b u) (w : Point r x)
    (k : floorOK y r h a b = true) : (y:ℝ) ≤ Q*(x^2-((h:ℝ)/scale)^2)*u := by
  have dp : 0 < scale := by norm_num [scale]
  have t := Nat.cast_le (α:=ℝ) |>.mpr (Nat.ble_eq.mp k)
  push_cast at t
  rw [d_cast,q_cast,←w.eq,←p.eq] at t
  apply (mul_le_mul_iff_left₀ (mul_pos (mul_pos dp dp) p.pos)).mp
  field_simp
  linarith only [t]
theorem each {f : ℕ → Bool} {n : ℕ} (h : every f n = true) (i : ℕ) (g : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (f n && every f n) = true at h
    rw [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ g) with rfl|e
    · exact h.1
    exact ih h.2 e
def checkTerms (u : Uni) (r h a b m : ℕ) :=
  Nat.beq u.on 1 && near u.a0 (q*a) m && near u.a1 (q*b) m &&
  floorOK u.v0 r h a m && floorOK u.v1 r h b m &&
  near u.b0 (q*a^2) (m^2) && near u.b1 (q*(a*b)) (m*m) && near u.b2 (q*b^2) (m^2) &&
  near u.c0 (q*a^3) (m^3) && near u.c1 (q*(a^2*b)) (m^2*m) &&
  near u.c2 (q*(a*b^2)) (m*m^2) && near u.c3 (q*b^3) (m^3) &&
  nearRad u.q0 (q*D*a) (delta r*m*m) &&
  nearRad u.q1 (q*D*b) (delta r*m*m) &&
  nearRad u.Q0 (q*D*(a^2)) (delta r*(m^2)*(m^2)) &&
  nearRad u.Q1 (q*D*(a*b)) (delta r*(m*m)*(m*m)) &&
  nearRad u.Q2 (q*D*(b^2)) (delta r*(m^2)*(m^2)) &&
  near u.r0 (q*D*a) (r*m) &&
  near u.r1 (q*D*b) (r*m) &&
  near u.R0 (q*D*(a^2)) (r*(m^2)) &&
  near u.R1 (q*D*(a*b)) (r*(m*m)) &&
  near u.R2 (q*D*(b^2)) (r*(m^2)) &&
  nearRad u.s0 (q*D*D*a) (delta r*m*m*r*r) &&
  nearRad u.s1 (q*D*D*b) (delta r*m*m*r*r) &&
  nearRad u.S0 (q*D*D*(a^2)) (delta r*(m^2)*(m^2)*r*r) &&
  nearRad u.S1 (q*D*D*(a*b)) (delta r*(m*m)*(m*m)*r*r) &&
  nearRad u.S2 (q*D*D*(b^2)) (delta r*(m^2)*(m^2)*r*r)
theorem terms_ok {U : Uni} {m : ℕ} (w : Point r x) (A : Frac a m u) (B : Frac b m v)
    (ok : checkTerms U r h a b m = true) :
    Axis U u v x (((h:ℝ)/scale)^2) ∧ Detail U u v x := by
  simp only [checkTerms,Bool.and_eq_true,Nat.beq_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨on,a0⟩,a1⟩,v0⟩,v1⟩,b0⟩,b1⟩,b2⟩,c0⟩,c1⟩,c2⟩,c3⟩,
    q0⟩,q1⟩,q2⟩,q3⟩,q4⟩,r0⟩,r1⟩,r2⟩,r3⟩,r4⟩,s0⟩,s1⟩,s2⟩,s3⟩,s4⟩
  have P := A.pow 2
  have M := A.mul B
  have N := B.pow 2
  exact ⟨⟨on,A.val a0,B.val a1,A.lower w v0,B.lower w v1⟩,
    ⟨⟨P.val b0,M.val b1,N.val b2,(A.pow 3).val c0,(P.mul B).val c1,(A.mul N).val c2,(B.pow 3).val c3⟩,
    ⟨A.recQ w q0,B.recQ w q1,P.recQ w q2,M.recQ w q3,N.recQ w q4⟩,
    ⟨A.recR w r0,B.recR w r1,P.recR w r2,M.recR w r3,N.recR w r4⟩,
    ⟨A.recS w s0,B.recS w s1,P.recS w s2,M.recS w s3,N.recS w s4⟩⟩⟩
end T31.Node.Red
end
