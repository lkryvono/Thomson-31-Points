module
public import T31.Rat

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix
open Speed
noncomputable section

/-- A guard is carried alongside the exact R3 interval. -/
structure J where
  i : Speed.I
  ok : Bool
def exactI (x : ℕ) : J := ⟨pt x,true⟩
def input (x : I) : J := ⟨x,true⟩
def oneI := exactI Speed.unit
def Fits (x : I) (a : ℝ) := v x.l ≤ a ∧ a ≤ v x.h
def Mem (x : J) (a : ℝ) := x.ok = true → Fits x.i a
def J.a (x y : J) := mk (x.i.a y.i) (x.ok && y.ok && Nat.blt 0 (plus x.i.l y.i.l))
def J.s (x y : J) := mk (x.i.s y.i) (x.ok && y.ok && Nat.blt 0 (minus x.i.l y.i.h))
def J.neg (x : J) := mk x.i.neg (x.ok && Nat.blt 0 (opp x.i.h))
def J.half (x : J) := mk x.i.half x.ok
def J.quart (x : J) := x.half.half
def J.inv (x : J) := mk x.i.inv (x.ok && Nat.blt C x.i.l)
def J.pp (x y : J) := mk (x.i.pp y.i) (x.ok && y.ok && Nat.ble C x.i.l && Nat.ble C y.i.l)
def J.xp (x y : J) := mk (x.i.xp y.i)
  (x.ok && y.ok && Nat.ble C y.i.l &&
   Nat.blt 0 (raw x.i.l (if Nat.ble C x.i.l then y.i.l else y.i.h)))
def J.cut (x y : J) := mk (x.i.cut y.i) (x.ok && y.ok)
def J.sq (x : J) := mk x.i.sq (x.ok && Nat.blt 0 (opp x.i.h) && Nat.blt 0 (raw
  (mx (mx x.i.l (opp x.i.h)) C) (mx (mx x.i.l (opp x.i.h)) C)))

variable {x y : J} {a b : ℝ}
theorem pair {l h : ℕ} (e : v l ≤ a) (f : a ≤ v h) : Fits ⟨l,h⟩ a := ⟨e,f⟩

theorem exact_mem (k : ℕ) : Mem (exactI k) (v k) := fun _ => ⟨le_rfl,le_rfl⟩
theorem one_mem : Mem oneI 1 := by rw [← one]; exact exact_mem _
theorem Mem.add (hx : Mem x a) (hy : Mem y b) : Mem (x.a y) (a+b) := by
  intro o
  simp only [J.a,Bool.and_eq_true,Nat.blt_eq] at o
  obtain ⟨⟨h,k⟩,g⟩ := o
  have g1 := (plus_lo (a:=x.i.l) (b:=y.i.l) g).trans_le (add_le_add (hx h).1 (hy k).1)
  have g2 := (add_le_add (hx h).2 (hy k).2).trans (plus_hi x.i.h y.i.h)
  exact pair g1 g2
theorem Mem.s (hx : Mem x a) (hy : Mem y b) : Mem (x.s y) (a-b) := by
  intro o
  simp only [J.s,Bool.and_eq_true,Nat.blt_eq] at o
  obtain ⟨⟨h,k⟩,g⟩ := o
  exact ⟨(minus_lo g).trans_le (sub_le_sub (hx h).1 (hy k).2),
    (sub_le_sub (hx h).2 (hy k).1).trans (minus_hi ..)⟩
theorem Mem.neg (hx : Mem x a) : Mem x.neg (-a) := by
  intro o
  simp only [J.neg,Bool.and_eq_true,Nat.blt_eq] at o
  exact ⟨(opp_lo o.2).trans_le (neg_le_neg (hx o.1).2),
    (neg_le_neg (hx o.1).1).trans (opp_hi _)⟩
theorem half_core (l h : ℕ) (hl : v l ≤ a) (hh : a ≤ v h) :
    Fits (Speed.I.half ⟨l,h⟩) (a/2) := by
  have g1 := (half_lo l).trans (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 2))
  have g2 := (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2)).trans (half_hi h)
  exact pair g1 g2
theorem half_aux {x : I} (h : Fits x a) : Fits x.half (a/2) := by
  cases x; exact half_core _ _ h.1 h.2
theorem lift_core (f : I → I) (h : ∀ X, Fits X a → Fits (f X) b) (hx : Mem x a) :
    Mem ⟨f x.i,x.ok⟩ b := fun o => h _ (hx o)
theorem Mem.half (hx : Mem x a) : Mem x.half (a/2) := by
  exact lift_core I.half (fun _ h => half_aux h) hx
theorem Mem.quart (hx : Mem x a) : Mem x.quart (a/4) := by
  rw [show a/4=a/2/2 by ring]; exact hx.half.half

theorem Mem.inv (hx : Mem x a) : Mem x.inv (a⁻¹) := by
  intro o
  simp only [J.inv,Bool.and_eq_true,Nat.blt_eq] at o
  obtain ⟨l,h⟩ := hx o.1
  have t := positive o.2
  have g : C < x.i.h := by
    by_contra! e
    exact (t.trans_le (l.trans h)).not_ge (nonpos e)
  constructor
  · change v (C+Speed.S*Speed.S/(x.i.h-C)) ≤ _
    rw [v_add]
    exact (inv_lo g).trans (inv_anti₀ (t.trans_le l) h)
  · change _ ≤ v (C+above (Speed.S*Speed.S) (x.i.l-C))
    rw [v_add]
    exact (inv_anti₀ t l).trans (inv_hi o.2)

theorem Mem.pp (hx : Mem x a) (hy : Mem y b) : Mem (x.pp y) (a*b) := by
  intro o
  simp only [J.pp,Bool.and_eq_true,Nat.ble_eq] at o
  obtain ⟨⟨⟨e,f⟩,g⟩,h⟩ := o
  obtain ⟨l,u⟩ := hx e
  obtain ⟨k,t⟩ := hy f
  have ax := (nonneg g).trans l
  have by' := (nonneg h).trans k
  constructor
  · change v (C+(x.i.l-C)*(y.i.l-C)/Speed.S) ≤ _
    rw [v_add]
    apply le_trans (pp_lo ..)
    rw [w_eq g,w_eq h]
    exact mul_le_mul l k (nonneg h) ax
  · change _ ≤ v (C+above ((x.i.h-C)*(y.i.h-C)) Speed.S)
    rw [v_add]
    apply le_trans _ (pp_hi ..)
    have ll : a ≤ w (x.i.h-C) := u.trans (div_le_div_of_nonneg_right (cast_ge x.i.h C) pos.le)
    have rr : b ≤ w (y.i.h-C) := t.trans (div_le_div_of_nonneg_right (cast_ge y.i.h C) pos.le)
    exact mul_le_mul ll rr by' (ax.trans ll)

theorem Mem.xp (hx : Mem x a) (hy : Mem y b) : Mem (x.xp y) (a*b) := by
  intro o
  simp only [J.xp,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at o
  obtain ⟨⟨⟨e,f⟩,g⟩,h⟩ := o
  obtain ⟨l,u⟩ := hx e
  obtain ⟨k,t⟩ := hy f
  have pb := (nonneg g).trans k
  simp only [J.xp,Fits,I.xp,Nat.ble_eq]
  constructor
  · apply (prod_lo h).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right l pb)
    split
    · exact mul_le_mul_of_nonneg_left k (nonneg (by assumption))
    · exact mul_le_mul_of_nonpos_left t (nonpos (by omega))
  · apply le_trans _ (prod_hi ..)
    apply le_trans (mul_le_mul_of_nonneg_right u pb)
    split
    · exact mul_le_mul_of_nonneg_left t (nonneg (by assumption))
    · exact mul_le_mul_of_nonpos_left k (nonpos (by omega))

theorem Mem.cut (hx : Mem x a) (hy : Mem y a) : Mem (x.cut y) a := by
  intro o
  simp only [J.cut,Bool.and_eq_true] at o
  simp only [J.cut,Fits,I.cut,vx,vn]
  exact ⟨max_le (hx o.1).1 (hy o.2).1,le_min (hx o.1).2 (hy o.2).2⟩

theorem Fits.mag {X : I} (hx : Fits X a) : |a| ≤ v X.mag := by
  rw [I.mag,vx,abs_eq_max_neg]
  exact max_le_max hx.2 ((neg_le_neg hx.1).trans (opp_hi _))
theorem Mem.sq (hx : Mem x a) : Mem x.sq (a^2) := by
  intro o
  simp only [J.sq,Bool.and_eq_true,Nat.blt_eq] at o
  obtain ⟨⟨h,g⟩,l⟩ := o
  have t := hx h
  rw [← sq_abs, pow_two]
  constructor
  · apply (prod_lo l).trans
    rw [vx,vx,opp_lo g,bias]
    have u := max_le (max_le (t.1.trans (le_abs_self a))
      ((neg_le_neg t.2).trans (neg_le_abs a))) (abs_nonneg _)
    exact mul_le_mul u u (le_max_right ..) (abs_nonneg _)
  · exact (mul_le_mul t.mag t.mag (abs_nonneg _) ((abs_nonneg _).trans t.mag)).trans (prod_hi ..)
end
end T31.Fix
