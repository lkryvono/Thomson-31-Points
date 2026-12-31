module
public import T31.KnotRules

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def gMin (a b c : SideBox) :=
  maxN (Cert.gram a b c).l (maxN (Cert.gram b c a).l (Cert.gram c a b).l)
def gMeet (a b c : SideBox) : I := ⟨gMin a b c,top a b c⟩
variable {r u v : ℝ} {a b c : SideBox} {D g : I}
def Bounded (r : ℝ) := r ∈ Icc (0.519:ℝ) 1.0623
theorem gMin_ok (x : Side a r) (y : Side b u) (z : Side c v) :
    val (gMin a b c) ≤ Lane.gram r u v := by
  have p := (gram_box x y z).lo
  have q := (gram_box y z x).lo
  have t := (gram_box z x y).lo
  rw [show Lane.gram u v r = Lane.gram r u v by unfold Lane.gram Δ;ring] at q
  rw [show Lane.gram v r u = Lane.gram r u v by unfold Lane.gram Δ;ring] at t
  simp only [gMin,max_val,val_mono.map_max]
  exact max_le p (max_le q t)

theorem Bounded.tri (h : Bounded r) : 0<r ∧ r<2 ∧ Jet.dot.v r ^ 2 < 1 := by
  have a : 0<r := by linarith [h.1]
  have b : r<2 := by linarith [h.2]
  exact ⟨a,b,sub_pos.mp ((beta_id r).symm ▸ (mul_pos a (beta_pos a b)))⟩

structure FieldBox (a b c : SideBox) (g D : I) (r u v : ℝ) : Prop where
  x : Side a r
  y : Side b u
  z : Side c v
  r0 : Bounded r
  u0 : Bounded u
  v0 : Bounded v
  tri : Triangle r u v
  gi : E (inverse g) (Lane.gram r u v)⁻¹ 1000
  di : E (inverse D) (detR r u v)⁻¹ 1000
  root : E D (detR r u v) 1
  lo : big < D.l
theorem enc2 {x : ℝ} {a b : ℕ} (p : val a ≤ x) (q : x ≤ val b) : Enc ⟨a,b⟩ x := ⟨p,q⟩
theorem meet_data (x : Side a r) (y : Side b u) (z : Side c v)
    (R : Bounded r) (U : Bounded u) (V : Bounded v)
    (p : big+100000000 < gMin a b c) (rt : rootOK (gMeet a b c) D = true) :
    FieldBox a b c (gMeet a b c) D r u v := by
  obtain ⟨r1,r2,s⟩ := R.tri
  obtain ⟨u1,u2,t⟩ := U.tri
  obtain ⟨v1,v2,l⟩ := V.tri
  have h := gram_le_one (v:=v) r1 r2 u1 u2
  have a1 := gMin_ok x y z
  have lo : (0.001:ℝ) ≤ Lane.gram r u v :=
    (show (0.001:ℝ)=val (big+100000000) by rw [val_big];norm_num [scale]).trans_le ((val_mono p.le).trans a1)
  have f : Enc (gMeet a b c) (Lane.gram r u v) := enc2 a1 (top_bounds x y z h).1
  have g : E (gMeet a b c) (Lane.gram r u v) 1 := ⟨f,by rw [Nat.cast_one,abs_le];exact ⟨by linarith,h⟩⟩
  obtain ⟨L,P,M⟩ := f.root rt
  have ht : detR r u v ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using h⟩
  have D1 : E D (detR r u v) 1 := ⟨M,by rw [Nat.cast_one,abs_of_nonneg (show 0≤detR r u v from Real.sqrt_nonneg _)];exact ht⟩
  have D0 : (0.001:ℝ) ≤ detR r u v := (Real.le_sqrt (by norm_num) P.le).mpr (by linarith)
  refine ⟨x,y,z,R,U,V,⟨r1,r2,u1,v1,s,t,l,P⟩,g.inv ?_ ?_,D1.inv L ?_,D1,L⟩
  · dsimp only [gMeet];exact lt_trans (show big<big+100000000 by exact Nat.lt_add_of_pos_right (by decide)) p
  · norm_num;linarith
  norm_num;linarith

end
end T31.One.Lane.Fix
