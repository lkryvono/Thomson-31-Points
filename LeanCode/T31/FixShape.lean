module
public import T31.FixSquare

@[expose] public section

namespace T31.One.Lane.Fix
open Cert Face Set
noncomputable section
set_option maxHeartbeats 850000

structure Side (a : SideBox) (r : ℝ) : Prop where
  len : E a.r r 11
  sq : E a.x (r^2) 121
  dot : E a.t (Jet.dot.v r) 122

variable {a b c : SideBox} {r u v : ℝ}

theorem one : E uno 1 1 := by
  change E (cst unit) _ _
  simpa only [one_mul,Nat.cast_one] using E.cst 1
theorem two : E twice 2 2 := by
  change E (cst (2*unit)) _ _
  simpa only [Nat.cast_ofNat] using E.cst 2
theorem height : E ht (0.845^2) 1 := by
  have p : E (cst 84500000000) (0.845:ℝ) 1 :=
    E.iv _ _ (by norm_num [scale]) (by norm_num [scale]) (by norm_num)
  exact p.sq

theorem side_of {d : I} (s : E d r 11) : Side (sideBox d) r :=
  ⟨s,s.sq,one.sub s.sq.half⟩

theorem at_mesh {q : B4.Pack} {i : ℕ} (p : r ∈ Icc (lowerAt q i) (upperAt q i)) :
    Side (cellAt q.r.t.mesh i) r := by
  refine side_of (E.iv _ _ p.1 p.2 ?_)
  have lo : 0 ≤ lowerAt q i := div_nonneg (Nat.cast_nonneg _) scale_pos.le
  rw [abs_of_nonneg (lo.trans p.1)]
  refine p.2.trans ?_
  unfold upperAt meshVal
  rw [div_le_iff₀ scale_pos]
  have z : at40 (q.r.t.mesh (atN i 12 1)) 0 < 2^40 := fetch_lt ..
  have t := (Nat.cast_lt (α:=ℝ)).mpr z
  norm_num [scale] at t ⊢
  linarith

theorem cof_box (x : Side a r) (y : Side b u) (z : Side c v) :
    E (cof a b c) (Jet.dot.v r-Jet.dot.v u*Jet.dot.v v) (122+122*122) :=
  x.dot.sub (y.dot.mul z.dot)

theorem gram_box (x : Side a r) (y : Side b u) (z : Side c v) :
    Enc (Cert.gram a b c) (Lane.gram r u v) := by
  have s := ((one.sub y.dot.sq).mul (one.sub z.dot.sq)).sub (cof_box x y z).sq
  rw [show Lane.gram r u v = (1-(Jet.dot.v u)^2)*(1-(Jet.dot.v v)^2) -
    (Jet.dot.v r-Jet.dot.v u*Jet.dot.v v)^2 by unfold Lane.gram Δ; ring]
  exact s.toEnc

def top (a b c : SideBox) :=
  minN (big+unit) (minN (Cert.gram a b c).h (minN (Cert.gram b c a).h (Cert.gram c a b).h))

theorem gram_le_one {r u v : ℝ} (p : 0 < r) (t : r < 2) (q : 0 < u) (w : u < 2) :
    Lane.gram r u v ≤ 1 := by
  have h (s : ℝ) (s1 : 0 < s) (s2 : s < 2) : 0 ≤ 1-(Jet.dot.v s)^2 := by
    rw [beta_id];exact (mul_pos s1 (beta_pos s1 s2)).le
  have b := mul_le_mul (sub_le_self 1 (sq_nonneg (Jet.dot.v r)))
    (sub_le_self 1 (sq_nonneg (Jet.dot.v u))) (h u q w) (by norm_num)
  unfold Lane.gram Δ
  linarith only [b,sq_nonneg (Jet.dot.v v-Jet.dot.v r*Jet.dot.v u)]

theorem top_bounds (x : Side a r) (y : Side b u) (z : Side c v) (l : Lane.gram r u v ≤ 1) :
    Lane.gram r u v ≤ val (top a b c) ∧ val (top a b c) ≤ 1 := by
  have p := (gram_box x y z).hi
  have q := (gram_box y z x).hi
  have s := (gram_box z x y).hi
  rw [show Lane.gram u v r = Lane.gram r u v by unfold Lane.gram Δ;ring] at q
  rw [show Lane.gram v r u = Lane.gram r u v by unfold Lane.gram Δ;ring] at s
  have one_eq : val (big+unit) = 1 := by rw [val_big,unit_cast,div_self scale_pos.ne']
  unfold top
  simp only [min_val,val_mono.map_min,one_eq]
  exact ⟨le_min l (le_min p (le_min q s)),min_le_left ..⟩
end
end T31.One.Lane.Fix

-- The local theorem audit includes private lemmas.
