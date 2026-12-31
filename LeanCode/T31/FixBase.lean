module
public import T31.LanePenalty

@[expose] public section

/-! Fixed point endpoints in a box. A bound on the actual real
value suffices to handle every truncating subtraction in the lower
endpoints, even if an endpoint calculation itself underflows. -/
namespace T31.One.Lane.Fix
open Cert
noncomputable section
set_option maxHeartbeats 850000

def val (z : ℕ) : ℝ := ((z:ℝ) - big)/scale
structure Enc (a : I) (x : ℝ) : Prop where
  lo : val a.l ≤ x
  hi : x ≤ val a.h

structure E (a : I) (x : ℝ) (m : ℕ) : Prop extends Enc a x where
  cap : |x| ≤ (m:ℝ)

variable {a b : I} {x y : ℝ} {m n : ℕ}

theorem sub_up (u v : ℕ) : (u:ℝ)-v ≤ ((u-v:ℕ):ℝ) := by
  rcases le_total u v with h|h
  · exact (sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)
  rw [Nat.cast_sub h]

theorem sub_lo {u v : ℕ} {r : ℝ} (p : 0 ≤ r) (h : (u:ℝ)-v ≤ r) :
    ((u-v:ℕ):ℝ) ≤ r := by
  rcases le_total u v with e|e
  · rwa [Nat.sub_eq_zero_of_le e,Nat.cast_zero]
  rwa [Nat.cast_sub e]

theorem nonneg {r : ℝ} (bd : |r| ≤ (m:ℝ)) (sm : m ≤ 10^44) :
    0 ≤ (big:ℝ) + scale*r := by
  have b := bd.trans (Nat.cast_le.mpr sm)
  norm_num [scale,big,Nat.shiftLeft_eq] at b ⊢
  linarith only [(abs_le.mp b).1]

theorem Enc.neg (u : Enc a x) (bd : 0 ≤ (big:ℝ)+scale*(-x)) : Enc (negI a) (-x) := by
  obtain ⟨l,h⟩ := u
  unfold val at l h
  rw [div_le_iff₀ scale_pos] at l
  rw [le_div_iff₀ scale_pos] at h
  constructor
  · change val (2*big-a.h) ≤ -x
    rw [val,div_le_iff₀ scale_pos,sub_le_iff_le_add',mul_comm (-x)]
    apply sub_lo bd
    push_cast
    linarith
  · change -x ≤ val (2*big-a.l)
    rw [val,le_div_iff₀ scale_pos]
    have w := sub_up (2*big) a.l
    push_cast at w
    linarith only [l,w]

theorem Enc.add (u : Enc a x) (v : Enc b y) (bd : 0 ≤ (big:ℝ)+scale*(x+y)) :
    Enc (Cert.addI a b) (x+y) := by
  obtain ⟨l,h⟩ := u
  obtain ⟨s,t⟩ := v
  unfold val at l h s t
  rw [div_le_iff₀ scale_pos] at l s
  rw [le_div_iff₀ scale_pos] at h t
  constructor
  · change val (a.l+b.l-big) ≤ x+y
    rw [val,div_le_iff₀ scale_pos,sub_le_iff_le_add',mul_comm (x+y)]
    apply sub_lo bd
    push_cast
    linarith
  · change x+y ≤ val (a.h+b.h-big)
    rw [val,le_div_iff₀ scale_pos]
    have w := sub_up (a.h+b.h) big
    push_cast at w
    linarith only [h,t,w]

theorem E.neg (u : E a x m) (sm : m ≤ 10^44 := by decide) : E (negI a) (-x) m := by
  have p := (abs_neg x).trans_le u.cap
  exact ⟨u.toEnc.neg (nonneg p sm),p⟩
theorem E.add (u : E a x m) (v : E b y n) (sm : m+n ≤ 10^44 := by decide) :
    E (Cert.addI a b) (x+y) (m+n) := by
  have p : |x+y| ≤ ((m+n:ℕ):ℝ) := by rw [Nat.cast_add]; exact (abs_add_le ..).trans (add_le_add u.cap v.cap)
  exact ⟨u.toEnc.add v.toEnc (nonneg p sm),p⟩

theorem floor_le (a b : ℕ) : ((a/b:ℕ):ℝ) * b ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b
theorem le_ceil (a b : ℕ) (p : 0 < b) : (a:ℝ) ≤ (( (a+(b-1))/b : ℕ):ℝ) * b := by
  have q := Nat.mod_add_div (a+(b-1)) b
  have h := Nat.mod_lt (a+(b-1)) p
  have t : a ≤ ((a+(b-1))/b)*b := by rw [Nat.mul_comm];omega
  exact_mod_cast t

theorem Enc.half (u : Enc a x) : Enc (divI a) (x/2) := by
  obtain ⟨l,h⟩ := u
  unfold val at l h
  rw [div_le_iff₀ scale_pos] at l
  rw [le_div_iff₀ scale_pos] at h
  constructor
  · change val ((a.l+big)/2) ≤ x/2
    rw [val,div_le_iff₀ scale_pos]
    have q := floor_le (a.l+big) 2
    push_cast at q
    linarith only [q,l]
  · change x/2 ≤ val ((a.h+big+1)/2)
    rw [val,le_div_iff₀ scale_pos]
    have q := le_ceil (a.h+big) 2 (by decide)
    norm_num at q
    linarith only [q,h]

theorem E.half (u : E a x m) : E (divI a) (x/2) m := by
  refine ⟨u.toEnc.half,?_⟩
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [u.cap,abs_nonneg x]
end
end T31.One.Lane.Fix

-- The local theorem audit includes private lemmas.
