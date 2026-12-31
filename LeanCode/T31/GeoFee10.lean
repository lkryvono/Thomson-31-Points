module
public import T31.GeoPack10
public import T31.GeoCurve10
public import T31.NodeGram9
@[expose] public section
/-! # The fees of one tile
A tile is a product of three intervals of chords; `xl ≤ 2^20 cos ≤ xh` on each of them. `dm/2^20` is a lower bound of
`D` on the tile. All numbers are natural; subtraction is truncated. -/
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face CaseGeometry
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option linter.all false

def QQ : ℕ := 1048576
abbrev qr : ℝ := 1048576
theorem QQ_eq : (QQ:ℝ) = qr := by unfold QQ;norm_num

theorem monus_ge (a b : ℕ) : (a:ℝ)-b ≤ ((Nat.sub a b:ℕ):ℝ) := by
  have : a ≤ (a-b)+b := by omega
  have : (a:ℝ) ≤ ((a-b:ℕ):ℝ)+b := by exact_mod_cast this
  change _ ≤ (((a-b:ℕ)):ℝ)
  linarith only [this]
theorem monus_le {a b : ℕ} {x : ℝ} (x0 : 0 ≤ x) (h : (a:ℝ)-b ≤ x) : ((Nat.sub a b:ℕ):ℝ) ≤ x := by
  change (((a-b:ℕ)):ℝ) ≤ x
  rcases le_total b a with u|u
  · rw [Nat.cast_sub u];exact h
  · rw [Nat.sub_eq_zero_of_le u];simpa using x0
theorem nn (a : ℕ) : (0:ℝ) ≤ a := Nat.cast_nonneg a

/-- `l ≤ 2^20 t ≤ h ≤ 2^20` -/
structure Cos (lo hi : ℕ) (t : ℝ) : Prop where
  l : (lo:ℝ) ≤ qr*t
  h : qr*t ≤ hi
  u : (hi:ℝ) ≤ qr

theorem Cos.nonneg {l h : ℕ} {t : ℝ} (c : Cos l h t) : 0 ≤ t := by
  have := (nn l).trans c.l
  unfold qr at this
  linarith
theorem Cos.le_one {l h : ℕ} {t : ℝ} (c : Cos l h t) : t ≤ 1 := by
  have := c.h.trans c.u
  unfold qr at this
  linarith

variable {tl th al ah bl bh c1 ch cl gq dm : ℕ} {t a b g : ℝ}

/-- products of the bounds -/
theorem Cos.mul_low (x : Cos tl th t) (y : Cos al ah a) : ((tl*al:ℕ):ℝ) ≤ qr^2*(t*a) := by
  push_cast
  calc (tl:ℝ)*al ≤ (qr*t)*(qr*a) := mul_le_mul x.l y.l (nn _) ((nn _).trans x.l)
    _ = _ := by ring
theorem Cos.mul_high (x : Cos tl th t) (y : Cos al ah a) : qr^2*(t*a) ≤ ((th*ah:ℕ):ℝ) := by
  push_cast
  calc qr^2*(t*a) = (qr*t)*(qr*a) := by ring
    _ ≤ _ := mul_le_mul x.h y.h ((nn _).trans y.l) (nn _)

/-! ## the three numerators -/
def gapT (bl bh al ah : ℕ) : ℕ := Nat.add (Nat.sub bl ah) (Nat.sub al bh)
def ownN (tl al ah bl bh : ℕ) : ℕ :=
  Nat.sub (Nat.mul (Nat.sub QQ tl) (Nat.sub QQ tl)) (Nat.mul (gapT bl bh al ah) (gapT bl bh al ah))

theorem gap_ok (x : Cos al ah a) (y : Cos bl bh b) : ((gapT bl bh al ah:ℕ):ℝ)^2 ≤ (qr*(a-b))^2 := by
  have k : ((gapT bl bh al ah:ℕ):ℝ) ≤ |qr*(a-b)| := by
    unfold gapT
    rw [Nat.add_eq,Nat.cast_add]
    rcases le_total bl ah with u|u
    · have z : Nat.sub bl ah = 0 := Nat.sub_eq_zero_of_le u
      rw [z,Nat.cast_zero,zero_add]
      exact monus_le (abs_nonneg _) (le_trans (by linarith only [x.l,y.h]) (le_abs_self _))
    · have w : al ≤ bh := by
        have h1 : (al:ℝ) ≤ ah := x.l.trans x.h
        have h2 : (bl:ℝ) ≤ bh := y.l.trans y.h
        have h3 : (ah:ℝ) ≤ bl := by exact_mod_cast u
        have : (al:ℝ) ≤ bh := by linarith only [h1,h2,h3]
        exact_mod_cast this
      have z : Nat.sub al bh = 0 := Nat.sub_eq_zero_of_le w
      rw [z,Nat.cast_zero,add_zero]
      exact monus_le (abs_nonneg _) (le_trans (by linarith only [x.h,y.l]) (neg_le_abs _))
  rw [← sq_abs (qr*(a-b))]
  exact pow_le_pow_left₀ (nn _) k 2

theorem own_num (x : Cos tl th t) (y : Cos al ah a) (z : Cos bl bh b) :
    qr^2*ownP t a b ≤ (ownN tl al ah bl bh:ℕ) := by
  refine le_trans ?_ (monus_ge _ _)
  have e := gap_ok y z
  have p : qr-qr*t ≤ ((Nat.sub QQ tl:ℕ):ℝ) := le_trans (by rw [QQ_eq];linarith only [x.l]) (monus_ge _ _)
  have p0 : 0 ≤ qr-qr*t := by linarith only [x.h,x.u]
  have q := mul_le_mul p p p0 (nn _)
  push_cast [Nat.mul_eq]
  unfold ownP
  linarith only [e,q]

/-- the square of `D`, at scale `2^40` -/
structure Gq (gq : ℕ) (g : ℝ) : Prop where
  l : 0 ≤ g
  h : qr^2*g ≤ gq

structure Rat3 (tl th c1 ch cl : ℕ) : Prop where
  c1 : (3*th-qr)*qr^3 ≤ c1*((qr-th)*(qr+tl)^2)
  ch : 2*qr^2 ≤ ch*(qr+tl)
  cl : (cl:ℝ)*(qr+th) ≤ 2*qr^2
  hi : (th:ℝ) < qr

/-- `t` moves, the angle lies opposite to the side with cosine `a`, `b` is the third side. -/
def offN (tl th c1 ch cl al ah bl bh sa ra gq : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.mul (Nat.mul c1 (Nat.sub (Nat.mul bh QQ) (Nat.mul tl al))) gq)
    (Nat.mul (Nat.mul ch sa) (Nat.sub (Nat.mul th bh) (Nat.mul al QQ))))
    (Nat.mul (Nat.mul cl ra) (Nat.sub (Nat.mul al QQ) (Nat.mul th bh)))

theorem off_num (x : Cos tl th t) (y : Cos al ah a) (z : Cos bl bh b) (r : Rat3 tl th c1 ch cl) (G : Gq gq g)
    {sa ra : ℕ} (hs : qr^2*(1-a^2) ≤ sa) (hr : (ra:ℝ) ≤ qr^2*(1-a^2)) (t3 : 1 ≤ 3*t) {o : ℝ}
    (ho : o*((1-t)*(1+t)^2) = (3*t-1)*(b-t*a)*g - 2*(a-t*b)*(1-t^2)*(1-a^2)) :
    qr^5*o ≤ (offN tl th c1 ch cl al ah bl bh sa ra gq:ℕ) := by
  have t0 := x.nonneg
  have qp : (0:ℝ) < qr := by norm_num
  have t1 : t < 1 := by
    have := x.h.trans_lt r.hi
    by_contra h
    have := mul_le_mul_of_nonneg_left (not_lt.mp h) qp.le
    linarith
  have a2 : a^2 ≤ 1 := by nlinarith only [y.nonneg,y.le_one]
  have u : 0 < (1-t)*(1+t)^2 := by have : 0 < 1-t := by linarith
                                   positivity
  have u1 : 0 < 1+t := by linarith
  -- the coefficient of the first term
  obtain ⟨C,hC⟩ : ∃ C, C*((1-t)*(1+t)^2) = 3*t-1 := ⟨(3*t-1)/((1-t)*(1+t)^2),div_mul_cancel₀ _ u.ne'⟩
  obtain ⟨T,hT⟩ : ∃ T, T*(1+t) = 2 := ⟨2/(1+t),div_mul_cancel₀ _ u1.ne'⟩
  have C0 : 0 ≤ C := by
    refine nonneg_of_mul_nonneg_left (b := (1-t)*(1+t)^2) ?_ u
    rw [hC];linarith
  have C1 : qr*C ≤ c1 := by
    have v0 : 0 < (qr-qr*t)*(qr+qr*t)^2 := by
      have : 0 < qr-qr*t := by nlinarith only [t1,qp]
      positivity
    have e : (qr*C)*((qr-qr*t)*(qr+qr*t)^2) = (3*(qr*t)-qr)*qr^3 := by linear_combination qr^4*hC
    have k : (3*(qr*t)-qr)*qr^3 ≤ (c1:ℝ)*((qr-qr*t)*(qr+qr*t)^2) := by
      refine (mul_le_mul_of_nonneg_right (by linarith only [x.h]) (by positivity)).trans (r.c1.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ (nn _)
      refine mul_le_mul (by linarith only [x.h]) (pow_le_pow_left₀ (add_nonneg qp.le (nn _)) (by linarith only [x.l]) 2)
        (by positivity) ?_
      nlinarith only [t1,qp]
    rw [← e] at k
    exact le_of_mul_le_mul_right k v0
  have T0 : 0 ≤ T := nonneg_of_mul_nonneg_left (b := 1+t) (by rw [hT];norm_num) u1
  have Th : qr*T ≤ ch := by
    have e : (qr*T)*(qr+qr*t) = 2*qr^2 := by linear_combination qr^2*hT
    have k : 2*qr^2 ≤ (ch:ℝ)*(qr+qr*t) := r.ch.trans (mul_le_mul_of_nonneg_left (by linarith only [x.l]) (nn _))
    rw [← e] at k
    exact le_of_mul_le_mul_right k (by positivity)
  have Tl : (cl:ℝ) ≤ qr*T := by
    have e : (qr*T)*(qr+qr*t) = 2*qr^2 := by linear_combination qr^2*hT
    have k : (cl:ℝ)*(qr+qr*t) ≤ 2*qr^2 := (mul_le_mul_of_nonneg_left (by linarith only [x.h]) (nn _)).trans r.cl
    rw [← e] at k
    exact le_of_mul_le_mul_right k (by positivity)
  have eo : o = C*(b-t*a)*g - T*(a-t*b)*(1-a^2) := by
    refine mul_right_cancel₀ u.ne' ?_
    rw [ho]
    linear_combination -(b-t*a)*g*hC + (a-t*b)*(1-a^2)*(1-t)*(1+t)*hT
  -- first term
  have F1 : qr^5*(C*(b-t*a)*g) ≤ ((Nat.mul (Nat.mul c1 (Nat.sub (Nat.mul bh QQ) (Nat.mul tl al))) gq:ℕ):ℝ) := by
    have k : qr^2*(b-t*a) ≤ ((Nat.sub (Nat.mul bh QQ) (Nat.mul tl al):ℕ):ℝ) := by
      refine le_trans ?_ (monus_ge _ _)
      have h1 := x.mul_low y
      have h2 := mul_le_mul_of_nonneg_right z.h qp.le
      rw [Nat.mul_eq,Nat.mul_eq,Nat.cast_mul bh,QQ_eq]
      linarith only [h1,h2]
    push_cast [Nat.mul_eq] at k ⊢
    have h1 : (qr*C)*(qr^2*(b-t*a)) ≤ (c1:ℝ)*((Nat.sub (bh*QQ) (tl*al):ℕ):ℝ) :=
      (mul_le_mul_of_nonneg_left k (by positivity)).trans (mul_le_mul_of_nonneg_right C1 (nn _))
    calc qr^5*(C*(b-t*a)*g) = ((qr*C)*(qr^2*(b-t*a)))*(qr^2*g) := by ring
      _ ≤ ((c1:ℝ)*((Nat.sub (bh*QQ) (tl*al):ℕ):ℝ))*(qr^2*g) := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by positivity) G.l)
      _ ≤ _ := mul_le_mul_of_nonneg_left G.h (mul_nonneg (nn _) (nn _))
  have L : (al:ℝ)*qr - th*bh ≤ qr^2*(a-t*b) := by
    have h1 := x.mul_high z
    have h2 := mul_le_mul_of_nonneg_right y.l qp.le
    push_cast at h1
    linarith only [h1,h2]
  have s0 : 0 ≤ qr^2*(1-a^2) := by have : 0 ≤ 1-a^2 := by linarith
                                   positivity
  have F2 : -(qr^5*(T*(a-t*b)*(1-a^2))) ≤
      ((Nat.mul (Nat.mul ch sa) (Nat.sub (Nat.mul th bh) (Nat.mul al QQ)):ℕ):ℝ) -
      ((Nat.mul (Nat.mul cl ra) (Nat.sub (Nat.mul al QQ) (Nat.mul th bh)):ℕ):ℝ) := by
    push_cast [Nat.mul_eq]
    rcases le_total (al*QQ) (th*bh) with w|w
    · rw [show Nat.sub (al*QQ) (th*bh) = 0 from Nat.sub_eq_zero_of_le w,Nat.cast_zero,mul_zero,sub_zero]
      have k : -(qr^2*(a-t*b)) ≤ ((Nat.sub (th*bh) (al*QQ):ℕ):ℝ) := by
        refine le_trans ?_ (monus_ge _ _)
        push_cast [QQ_eq]
        linarith only [L]
      have h := mul_le_mul Th hs s0 (nn _)
      calc -(qr^5*(T*(a-t*b)*(1-a^2))) = ((qr*T)*(qr^2*(1-a^2)))*(-(qr^2*(a-t*b))) := by ring
        _ ≤ ((qr*T)*(qr^2*(1-a^2)))*((Nat.sub (th*bh) (al*QQ):ℕ):ℝ) :=
          mul_le_mul_of_nonneg_left k (mul_nonneg (by positivity) s0)
        _ ≤ _ := mul_le_mul_of_nonneg_right h (nn _)
    · rw [show Nat.sub (th*bh) (al*QQ) = 0 from Nat.sub_eq_zero_of_le w,Nat.cast_zero,mul_zero,zero_sub]
      have w' : ((Nat.sub (al*QQ) (th*bh):ℕ):ℝ) = al*qr - th*bh := by
        change (((al*QQ-th*bh:ℕ)):ℝ) = _
        rw [Nat.cast_sub w];push_cast [QQ_eq];ring
      have k : ((Nat.sub (al*QQ) (th*bh):ℕ):ℝ) ≤ qr^2*(a-t*b) := by rw [w'];exact L
      have h := mul_le_mul Tl hr (nn _) (by positivity)
      have := mul_le_mul h k (nn _) (mul_nonneg (by positivity) s0)
      calc -(qr^5*(T*(a-t*b)*(1-a^2))) = -((qr*T*(qr^2*(1-a^2)))*(qr^2*(a-t*b))) := by ring
        _ ≤ _ := neg_le_neg this
  refine le_trans ?_ (monus_ge _ _)
  rw [eo,Nat.add_eq,Nat.cast_add]
  linarith only [F1,F2]

/-- `t` moves, second derivative of `-D` -/
def detN (tl sa sb ah bh gq : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.mul 2 (Nat.sub QQ tl)) (Nat.mul sa sb))
    (Nat.mul (Nat.mul gq (Nat.sub (Nat.mul ah bh) (Nat.mul tl QQ))) QQ)

theorem det_num (x : Cos tl th t) (y : Cos al ah a) (z : Cos bl bh b) (G : Gq gq g) {sa sb : ℕ}
    (hs : qr^2*(1-a^2) ≤ sa) (hr : qr^2*(1-b^2) ≤ sb) :
    qr^5*(2*(1-t)*((1-a^2)*(1-b^2)) - g*(t-a*b)) ≤ (detN tl sa sb ah bh gq:ℕ) := by
  have qp : (0:ℝ) < qr := by norm_num
  have a2 : a^2 ≤ 1 := by nlinarith only [y.nonneg,y.le_one]
  have b2 : b^2 ≤ 1 := by nlinarith only [z.nonneg,z.le_one]
  have a3 : 0 ≤ qr^2*(1-a^2) := mul_nonneg (by positivity) (by linarith only [a2])
  have b3 : 0 ≤ qr^2*(1-b^2) := mul_nonneg (by positivity) (by linarith only [b2])
  have p : qr*(1-t) ≤ ((Nat.sub QQ tl:ℕ):ℝ) := le_trans (by rw [QQ_eq];linarith only [x.l]) (monus_ge _ _)
  have k : -(qr^2*(t-a*b)) ≤ ((Nat.sub (Nat.mul ah bh) (Nat.mul tl QQ):ℕ):ℝ) := by
    refine le_trans ?_ (monus_ge _ _)
    have h1 := y.mul_high z
    have h2 := mul_le_mul_of_nonneg_right x.l qp.le
    push_cast [Nat.mul_eq,QQ_eq] at h1 ⊢
    linarith only [h1,h2]
  unfold detN
  push_cast [Nat.mul_eq,Nat.add_eq,QQ_eq] at k ⊢
  have h1 := mul_le_mul p (mul_le_mul hs hr b3 (nn _)) (mul_nonneg a3 b3) (nn _)
  have h2 := (mul_le_mul_of_nonneg_left k (mul_nonneg (by positivity) G.l : 0 ≤ qr^2*g)).trans
    (mul_le_mul_of_nonneg_right G.h (nn _))
  have h3 := mul_le_mul_of_nonneg_right h2 qp.le
  linarith only [h1,h3]

theorem gram_num (x : Cos tl th t) (y : Cos al ah a) (z : Cos bl bh b) {sa sb : ℕ}
    (hs : qr^2*(1-a^2) ≤ sa) (hr : qr^2*(1-b^2) ≤ sb) (g0 : 0 ≤ dq t a b)
    (h : Nat.mul sa sb ≤ Nat.add (Nat.mul (Nat.mul gq QQ) QQ)
      (Nat.mul (gapT (Nat.mul tl QQ) (Nat.mul th QQ) (Nat.mul al bl) (Nat.mul ah bh))
        (gapT (Nat.mul tl QQ) (Nat.mul th QQ) (Nat.mul al bl) (Nat.mul ah bh)))) : Gq gq (dq t a b) := by
  refine ⟨g0,?_⟩
  have qp : (0:ℝ) < qr := by norm_num
  have a2 : a^2 ≤ 1 := by nlinarith only [y.nonneg,y.le_one]
  have b2 : b^2 ≤ 1 := by nlinarith only [z.nonneg,z.le_one]
  have a3 : 0 ≤ qr^2*(1-a^2) := mul_nonneg (by positivity) (by linarith only [a2])
  have b3 : 0 ≤ qr^2*(1-b^2) := mul_nonneg (by positivity) (by linarith only [b2])
  have ab : (((Nat.mul al bl):ℕ):ℝ) ≤ qr^2*(a*b) := y.mul_low z
  have AB : qr^2*(a*b) ≤ (((Nat.mul ah bh):ℕ):ℝ) := y.mul_high z
  have tt : (((Nat.mul tl QQ):ℕ):ℝ) ≤ qr^2*t := by
    push_cast [Nat.mul_eq,QQ_eq];linarith only [mul_le_mul_of_nonneg_right x.l qp.le]
  have TT : qr^2*t ≤ (((Nat.mul th QQ):ℕ):ℝ) := by
    push_cast [Nat.mul_eq,QQ_eq];linarith only [mul_le_mul_of_nonneg_right x.h qp.le]
  generalize Nat.mul al bl = m1 at *
  generalize Nat.mul ah bh = m2 at *
  generalize Nat.mul tl QQ = m3 at *
  generalize Nat.mul th QQ = m4 at *
  have k : ((gapT m3 m4 m1 m2:ℕ):ℝ)^2 ≤ (qr^2*(t-a*b))^2 := by
    have k : ((gapT m3 m4 m1 m2:ℕ):ℝ) ≤ |qr^2*(t-a*b)| := by
      unfold gapT
      rw [Nat.add_eq,Nat.cast_add]
      rcases le_total m3 m2 with u|u
      · rw [show Nat.sub m3 m2 = 0 from Nat.sub_eq_zero_of_le u,Nat.cast_zero,zero_add]
        exact monus_le (abs_nonneg _) (le_trans (by linarith only [ab,TT]) (neg_le_abs _))
      · have w : m1 ≤ m4 := by
          have h3 : (m2:ℝ) ≤ m3 := by exact_mod_cast u
          have : (m1:ℝ) ≤ m4 := by linarith only [h3,ab,AB,tt,TT]
          exact_mod_cast this
        rw [show Nat.sub m1 m4 = 0 from Nat.sub_eq_zero_of_le w,Nat.cast_zero,add_zero]
        exact monus_le (abs_nonneg _) (le_trans (by linarith only [AB,tt]) (le_abs_self _))
    rw [← sq_abs (qr^2*(t-a*b))]
    exact pow_le_pow_left₀ (nn _) k 2
  have h' : ((Nat.mul sa sb:ℕ):ℝ) ≤ ((Nat.add (Nat.mul (Nat.mul gq QQ) QQ) (Nat.mul (gapT m3 m4 m1 m2) (gapT m3 m4 m1 m2)):ℕ):ℝ) := by
    exact_mod_cast h
  push_cast [Nat.mul_eq,Nat.add_eq,QQ_eq] at h'
  have h1 := mul_le_mul hs hr b3 (nn _)
  have e : dq t a b = (1-a^2)*(1-b^2) - (t-a*b)^2 := by unfold dq;ring
  have q2 : 0 < qr^2 := by positivity
  refine le_of_mul_le_mul_right (a := qr^2) ?_ q2
  rw [e]
  linarith only [h1,h',k]

end
end T31.Node
