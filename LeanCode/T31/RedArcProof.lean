module
public import T31.RedArc
public import T31.Vtx16
@[expose] public section
noncomputable section
namespace T31.One.Arc
open Real Speed G16.Red
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
theorem diff {x y k : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hk : 0 ≤ k) :
    arctan (x/y) = arctan (k/2048) + arctan ((2048*x-k*y)/(2048*y+k*x)) := by
  have g : (x/y) * -(k/2048) < 1 :=
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (by positivity))).trans_lt zero_lt_one
  have z := arctan_add g
  rw [arctan_neg, show (x/y + -(k/2048))/(1-x/y * -(k/2048)) =
    (2048*x-k*y)/(2048*y+k*x) by
      rw [div_eq_div_iff (by linarith) (by positivity)]
      field_simp
      ring] at z
  linarith only [z]

def band (k : ℕ) :=
   (lo k:ℝ) ≤ arctan ((k:ℝ)/2048)*10^16 ∧ arctan ((k:ℝ)/2048)*10^16 ≤ hi k
theorem den_pos (k : ℕ) : 0 < (den k:ℝ) := by unfold den; positivity
theorem delta (k : ℕ) :
    arctan (((k+1:ℕ):ℝ)/2048) = arctan ((k:ℝ)/2048) + arctan (2048 / (den k:ℝ)) := by
  push_cast
  rw [diff (k:=k) (by positivity) (by norm_num)]
  · unfold den; push_cast
    congr 2; ring
  · positivity
theorem step_bounds (k : ℕ) :
    (15*2048*(den k:ℝ)^4 - negNum k) ≤ arctan (2048/(den k:ℝ))*bot k ∧
    arctan (2048/(den k:ℝ))*bot k ≤ (upperNum k:ℝ) - negNum k := by
  have p := den_pos k
  have l := poly_bounds (x:=2048/(den k:ℝ)) (by positivity) 1
  norm_num [poly,mon] at l
  unfold negNum upperNum bot
  push_cast
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr l.1) (by positivity))
    apply le_of_eq; field_simp; ring
  · apply le_trans (mul_le_mul_of_nonneg_right l.2 (by positivity))
    apply le_of_eq; field_simp; ring

theorem band_ok (k : ℕ) (hk : k≤2048) : band k := by
  induction k with
  | zero => simp [band,init0.1,init0.2]
  | succ k ih =>
    obtain ⟨il,iu⟩ := ih (by omega)
    have h := step_ok k hk
    simp only [step,Bool.and_eq_true,Nat.ble_eq] at h
    have low := Nat.cast_le (α:=ℝ) |>.mpr h.1.2
    have high := Nat.cast_le (α:=ℝ) |>.mpr h.2
    push_cast at low high
    have p : 0 < (bot k:ℝ) := by unfold bot; have := den_pos k; push_cast; positivity
    have f := step_bounds k
    unfold band
    rw [delta]
    constructor
    · apply le_of_mul_le_mul_right _ p
      linarith only [low,mul_le_mul_of_nonneg_right il p.le,f.1]
    · apply le_of_mul_le_mul_right _ p
      linarith only [high,mul_le_mul_of_nonneg_right iu p.le,f.2]

theorem table (k : ℕ) (hk : k≤2048) :
    (l k:ℝ) ≤ arctan ((k:ℝ)/2048)*S ∧ arctan ((k:ℝ)/2048)*S ≤ h k := by
  have b := band_ok k hk
  have t : l k*1000000 ≤ lo k ∧ hi k ≤ h k*1000000 := by
    rcases hk.eq_or_lt with rfl|e
    · exact last
    have g := step_ok k e
    simp only [step,Bool.and_eq_true,Nat.ble_eq] at g
    exact g.1.1
  have a := (Nat.cast_le (α:=ℝ)).mpr t.1
  have c := (Nat.cast_le (α:=ℝ)).mpr t.2
  push_cast at a c
  unfold S; push_cast
  constructor <;> linarith only [a,c,b.1,b.2]
end T31.One.Arc
namespace T31.One.Arc
open Real Speed G16.Red
set_option maxHeartbeats 2400000
theorem tiny {z : ℝ} (hz : 0 ≤ z) (le : z ≤ 1/2048) :
    z*S-1 ≤ arctan z*S ∧ arctan z*S ≤ z*S := by
  have a := (poly_bounds hz 1).1
  have b := (poly_bounds hz 0).2
  norm_num [poly,mon] at a b
  have t := pow_le_pow_left₀ hz le 3
  unfold S; push_cast
  constructor <;> linarith only [a,b,t]

theorem residual {x y : ℕ} (hy : 0<y) (sm : x ≤ y) :
    Bundle (fast0 x y) (arctan ((x:ℝ)/y)) := by
  let k := x*2048/y
  have a : k*y ≤ x*2048 := Nat.div_mul_le_self .. 
  have b : x*2048 < (k+1)*y := (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self k)
  have hk : k ≤ 2048 := by
    apply Nat.le_of_mul_le_mul_right _ hy
    rw [Nat.mul_comm 2048]
    exact a.trans (Nat.mul_le_mul_right 2048 sm)
  let d := 2048*y+k*x
  let r := x*2048-k*y
  have pd : 0 < d := by unfold d; positivity
  have rlt : r<y := by unfold r; rw [Nat.add_mul,one_mul] at b;omega
  let z := (r:ℝ)/d
  have zz : z ≤ 1/2048 := by
    apply (div_le_div_iff₀ (by positivity : 0<(d:ℝ)) (by norm_num : (0:ℝ)<2048)).mpr
    rw [one_mul]
    exact_mod_cast (show r*2048 ≤ d by
      unfold d;rw [Nat.mul_comm r]; exact (Nat.mul_le_mul_left 2048 rlt.le).trans (Nat.le_add_right ..))
  let m := r*S/d
  have u : z*S ≤ (m:ℝ)+1 := by
    have e : r*S < (m+1)*d := (Nat.div_lt_iff_lt_mul pd).mp (Nat.lt_succ_self m)
    unfold z
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (d:ℝ))]
    exact_mod_cast e.le
  have w : (m:ℝ) ≤ z*S := (initial r d pd).1
  have t := tiny (by unfold z; positivity) zz
  have p := table k hk
  have g : arctan ((x:ℝ)/y) = arctan ((k:ℝ)/2048)+arctan z := by
    rw [diff (k:=k) (by positivity) (by positivity) (by positivity)]
    unfold z r d
    rw [Nat.cast_sub a];push_cast;rw [mul_comm (x:ℝ)]
  rw [g]
  constructor
  · change ((l k + (m-1):ℕ):ℝ) ≤ _
    rw [Nat.cast_add]
    apply add_le_of_le_sub_left
    apply sub_down
    · have e := nonneg (show 0 ≤ z by unfold z; positivity)
      linarith only [p.1,mul_nonneg e pos.le]
    · push_cast; linarith only [w,t.1,p.1]
  · change _ ≤ ((h k+(m+1):ℕ):ℝ)
    push_cast; linarith only [u,t.2,p.2]

theorem fast_bounds {x y : ℕ} (hy : 0 < y) :
    Bundle (fast x y) (arctan ((x:ℝ)/y)) := by
  by_cases g : y < x
  · have xp : 0 < x := by omega
    have a := residual (hy.trans g) g.le
    have b : arctan ((x:ℝ)/y) = π/2 - arctan ((y:ℝ)/x) := by
      rw [← arctan_inv_of_pos (by positivity : 0 < (y:ℝ)/x),inv_div]
    have l : (15707963267:ℕ) ≤ (π/2)*(S:ℝ) := by unfold S; push_cast; linarith only [pi_gt_d20]
    have u : (π/2)*(S:ℝ) ≤ (15707963268:ℕ) := by unfold S; push_cast; linarith only [pi_lt_d20]
    rw [b]
    simp only [Bundle,fast,show Nat.blt y x = true from Nat.blt_eq.mpr g,if_true]
    exact a.sub l u (arctan_lt_pi_div_two _).le
  simp only [Bundle,fast,show Nat.blt y x = false from Bool.eq_false_iff.mpr (fun z => g (Nat.blt_eq.mp z)),Bool.false_eq_true,if_false]
  exact residual hy (le_of_not_gt g)
end T31.One.Arc
namespace T31.One
open Real Speed
open Face (Δ)
noncomputable section

theorem sharp_angle {z x y : ℝ} {a d u : ℕ} (_hx : x^2 < 1) (_hy : y^2 < 1)
    (hd : 0 < Δ z x y) (hu : z-x*y ≤ ((a:ℝ)-C)/S)
    (pd : 0 < d) (ld : (d:ℝ)/S ≤ √(Δ z x y)) (rd : √(Δ z x y) ≤ ((u:ℝ)+1)/S) :
    (G16.Red.angle a d u:ℝ)/S ≤ CaseGeometry.angle z x y := by
  have ps := Arc.pos
  have πl : (15707963267:ℕ) ≤ (π/2)*(S:ℝ) := by unfold S; push_cast; linarith only [pi_gt_d20]
  have px : 0 < √(Δ z x y) := sqrt_pos.mpr hd
  rw [angle_arc hd,div_le_iff₀ ps]
  by_cases g : C ≤ a
  · have t := (Arc.fast_bounds (x:=a-C) pd).2
    rw [Nat.cast_sub g] at t
    have q : (z-x*y)/√(Δ z x y) ≤ ((a:ℝ)-C)/d := by
      rw [← div_div_div_cancel_right₀ (a:=(a:ℝ)-C) (b:=(d:ℝ)) ps.ne']
      exact div_le_div₀ (div_nonneg (sub_nonneg.mpr (by exact_mod_cast g)) ps.le) hu (by positivity) ld
    have l := mul_le_mul_of_nonneg_right (arctan_strictMono.monotone q) ps.le
    simp only [G16.Red.angle,show Nat.ble G16.Speed.C a = true from Nat.ble_eq_true_of_le g,if_true]
    apply sub_down (mul_nonneg (sub_nonneg.mpr (arctan_lt_pi_div_two _).le) ps.le)
    change ((15707963267:ℕ):ℝ) - G16.Red.fast (a-C) d true ≤ _
    linarith only [l,t,πl]
  have ge := le_of_not_ge g
  have t := (Arc.fast_bounds (x:=C-a) (y:=u+1) (by omega)).1
  rw [Nat.cast_sub ge,Nat.cast_add,Nat.cast_one] at t
  have q : ((C:ℝ)-a)/(u+1) ≤ -(z-x*y)/√(Δ z x y) := by
    have b : ((C:ℝ)-a)/S ≤ -(z-x*y) := by rw [← neg_sub,neg_div]; exact neg_le_neg hu
    have w : 0 ≤ ((C:ℝ)-a)/S := div_nonneg (sub_nonneg.mpr (by exact_mod_cast ge)) ps.le
    have v := div_le_div₀ (w.trans b) b px rd
    rwa [div_div_div_cancel_right₀ ps.ne'] at v
  have l := arctan_strictMono.monotone q
  rw [neg_div,arctan_neg] at l
  have k := mul_le_mul_of_nonneg_right l ps.le
  simp only [G16.Red.angle,show Nat.ble G16.Speed.C a = false from Bool.eq_false_iff.mpr (fun z => g (Nat.le_of_ble_eq_true z)),Bool.false_eq_true,if_false]
  change ((15707963267 + G16.Red.fast (C-a) (u+1) false:ℕ):ℝ) ≤ _
  rw [Nat.cast_add]
  linarith only [k,t,πl]
end
end T31.One
namespace T31.Fix
open Speed
open Face (Branch Jet Δ Δ_rot Δ_swap)
variable {d u : ℕ} {a b c : Side} {r s t : ℝ}
def sharp (a b c : Side) (d u n : ℕ) :=
  let z := dot a b c
  z.ok && Nat.ble n (G16.Red.angle z.i.h d u)

theorem sharp_angle_le {n : ℕ} (x : Good a r) (y : Good b s) (z : Good c t)
    (hy : (Jet.dot.v s)^2 < 1) (hz : (Jet.dot.v t)^2 < 1)
    (g : Root d u (Δ (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t)))
    (o : sharp a b c d u n = true) :
    (n:ℝ) ≤ Face.P16.S * CaseGeometry.angle (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t) := by
  simp only [sharp,Bool.and_eq_true,Nat.ble_eq] at o
  have hh := (x.dot y z o.1).2
  obtain ⟨hg,pd,lo,hi⟩ := g
  unfold v at hh
  unfold w at lo hi
  rw [← castS] at hh lo hi
  rw [Nat.cast_add,Nat.cast_one] at hi
  have e := One.sharp_angle hy hz hg hh pd lo hi
  rw [castS,div_le_iff₀ pos,mul_comm] at e
  exact le_trans (by exact_mod_cast o.2) e

end T31.Fix
