module
public import T31.JetMain

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set
structure Stable (a : Model) (r : ℝ) : Prop where
  B : a.B.At r
  w : a.w.At r
  C : a.C.At r
  a0 : a.a.At r
  b0 : a.b.At r
  z0 : a.z.At r

variable {s : ℝ}
theorem base_pos (p : 0<s) (q : s<2) : 0 < baseJet.v s := by
  change 0 < 4+(-1)*(s*s)
  nlinarith
theorem den_stable (p : 0<s) (q : s<2) : denJet.At s := by
  have K : baseJet.At s :=
    (Jet.constant_at 4 s).add (((Jet.linear_at s).mul (Jet.linear_at s)).scale _)
  have f := root_at K (base_pos p q)
  exact (Jet.recip_at (Real.sqrt_pos.mpr (base_pos p q)).ne').comp f

theorem flip_at (b : Bool) {f : Jet} (h : f.At s) : (flipJ b f).At s := by
  cases b
  · exact h
  exact h.scale _

theorem body_stable (p : 0<s) (q : s<2) (b : Bool) {B w m A x y z : Jet}
    (hB : B.At s) (hw : w.At s) (hm : m.At s) (hA : A.At s) (hx : x.At s)
    (hy : y.At s) (hz : z.At s) : Stable (body b B w m A x y z) s := by
  have d := den_stable p q
  have i : riJet.At s := (Jet.recip_at p.ne').comp (Jet.linear_at s)
  have mag := (Jet.constant_at 4 s).add (((hx.mul hx).add (hy.mul hy)).add (hz.mul hz))
  have C := (hA.add ((hm.mul mag).scale (-1))).scale (1/2)
  have U := ((hm.mul hx).add (hm.mul hx)).mul d
  have V := (flip_at b ((hm.mul hy).add (hm.mul hy))).mul i
  have e := (hm.mul hz).add (hm.mul hz)
  have Z := ((flip_at b (e.add e)).mul i).mul d
  exact ⟨hB,hw,C,U.add (V.scale (-1)),U.add V,Z⟩

theorem model_stable (d : Data) (dr l : ℕ) (p : 0<s) (q : s<2) : Stable (model d dr l) s := by
  have B := flip_at (dr.testBit 0) (arc_at d l (rawB d (dr/2)) s)
  have w := arc_at d l (rawW d d.w (dr/2)) s
  have z := Jet.constant_at 0 s
  unfold model
  dsimp only
  cases linked d (dr/2)
  · exact ⟨B,w,z,z,z,z⟩
  exact body_stable p q _ B w (arc_at ..) (arc_at ..) (arc_at ..) (arc_at ..) (arc_at ..)

theorem jet_regular (d : Data) (dr l : ℕ) (p : 0<s) (q : s<2) :
    Form.Regular (jetForm d dr l) s := by
  have h := model_stable d dr l p q
  exact ⟨((direct_at _ _ p).add h.B).add h.C,h.w.scale _,h.a0,h.b0,h.z0⟩

end
end T31.One.Lane.Fix
