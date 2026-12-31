module
public import T31.LineJet
public import T31.FixRoot

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

set_option maxRecDepth 8192
open Set
def baseJet := (Jet.constant 4).add (Jet.scale (-1) (Jet.linear.mul Jet.linear))
def riJet := Jet.recip.comp Jet.linear
def denJet := Jet.recip.comp (rootJet baseJet)

structure DenData (w : ℕ) (s : ℝ) : Prop where
  ri : JE (jet w 0) riJet s 2 4 16
  den : JE (jet w 6) denJet s 1 4 66

theorem fixed4 (s : ℝ) : JE (fixed 400000000000) (Jet.constant 4) s 4 0 0 := by
  have t := JE.fixed (m:=4) 400000000000 s (by norm_num [scale])
  rwa [show ((400000000000:ℕ):ℝ)/scale = 4 by norm_num [scale]] at t
theorem fixed0 (s : ℝ) : JE (fixed 0) (Jet.constant 0) s 0 0 0 := ⟨zero,zero,zero⟩

theorem r_bounds {s : ℝ} (b : s ∈ Icc (0.519:ℝ) 1.0623) :
    1 ≤ Real.sqrt (baseJet.v s) ∧ Real.sqrt (baseJet.v s) ≤ 2 := by
  have e : baseJet.v s = 4-s^2 := by
    simp [baseJet,Jet.add,Jet.scale,Jet.mul,Jet.linear,Jet.constant,sq,sub_eq_add_neg]
  rw [e]
  constructor
  · rw [Real.le_sqrt (by norm_num) (by nlinarith [b.1,b.2])]
    nlinarith [b.1,b.2]
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num,by nlinarith⟩

theorem inv_ok {s : ℝ} {a b w : ℕ} (u : measuredP (at40 a 0) ≤ s)
    (v : s ≤ measuredP b) (p : 0<at40 a 0)
    (z : s ∈ Icc (0.519:ℝ) 1.0623) (test : invTable a b w = true) :
    DenData (a >>> 80) s := by
  let R := J.mk (iv (at40 a 0) b) uno (cst 0)
  have r : JE R Jet.linear s 2 1 0 := by
    refine ⟨E.iv _ _ u v ?_,?_,zero⟩
    · norm_num [Jet.linear]; rw [abs_le];constructor <;> linarith [z.1,z.2]
    exact E.iv _ _ (by rw [unit_cast];norm_num [scale,Jet.linear]) (by rw [unit_cast];norm_num [scale,Jet.linear])
      (by norm_num [Jet.linear])
  have d := (fixed4 s).add ((r.mul r).neg)
  simp only [invTable,Bool.and_eq_true] at test
  obtain ⟨⟨a0,g⟩,c⟩ := test
  have h : big < R.x.l := by change big < big+at40 a 0;omega
  have cut := r_bounds z
  have root := d.root (n:=1) (r:=2) a0 (by rw [Nat.cast_ofNat];exact cut.2) (by
    change 1 ≤ ((1:ℕ):ℝ)*(Real.sqrt (baseJet.v s)+Real.sqrt (baseJet.v s))
    norm_num;linarith [cut.1])
  have rh := (d.x.toEnc.root a0).1
  refine ⟨(r.inv (n:=2) h ?_).contained g,(root.inv (n:=1) rh ?_).contained c⟩
  · norm_num [Jet.linear];linarith [z.1]
  rw [Nat.cast_one,one_mul];exact cut.1

end
end T31.One.Lane.Fix
