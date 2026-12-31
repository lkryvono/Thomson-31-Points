module
public import T31.RawAngle

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
variable {r u v F W : ℝ} {k n p z : ℕ} {d : Data} {f : Row}
theorem linear_dd (d : Data) (n k : ℕ) (s : ℝ) :
    (model d n k).B.dd s = 0 ∧ (model d n k).w.dd s = 0 := by
  simp only [model]
  cases linked d (n/2) <;> cases n.testBit 0 <;> simp [body,bare,flipJ,Jet.scale,arc,ext]

def apay (d : Data) (n k : ℕ) (r u v F : ℝ) :=
  let a := model d n k
  mrR a.w r * (F/(u*v)) + a.C.dd r*F + a.a.dd r*(F*Jet.dot.v u) +
    a.b.dd r*(F*Jet.dot.v v) + a.z.dd r*(F*detR r u v) + (direct d (n/2)).dd r*F

theorem apay_eq (d : Data) (n k : ℕ) (r u v F : ℝ) :
    F*ownCharge (jetForm d n k) r u v =
    apay d n k r u v F + (model d n k).z.d r*(F*(2*curve1 u v r)) := by
  obtain ⟨b,w⟩ := linear_dd d n k r
  simp only [apay,jetForm,ownCharge,Jet.scale,Jet.add,mrR,curve1,b,w]
  ring

theorem Envelope.main (P : Envelope f r u v F) (T : Triangle r u v)
    (hu : 0 ≤ Jet.dot.v u) (hv : 0 ≤ Jet.dot.v v) (g : 0 ≤ F)
    (C : Caps d n k (atN p 768 0) r) :
    AtFee (own4 1 f p) 1 (apay d n k r u v F) := by
  have v0 (i : ℕ) (hi : i<12) : lane (atN p 768 0) i = lane p i := by
    have e := get_sub 64 p 12 0 i hi
    rw [mul_zero,zero_add] at e;exact e
  have h0 := P.r2.raise _ (div_nonneg g (mul_pos T.left T.right).le) C.mr
  have h1 := P.r1.raise _ g C.C
  have h2 := P.y.raise _ (mul_nonneg g hu) C.A
  have h3 := P.z.raise _ (mul_nonneg g hv) C.B
  have h4 := P.d.raise _ (mul_nonneg g (Real.sqrt_nonneg _)) C.Z
  have h5 := P.r1.raise _ g C.R
  have u := (((((h0.add h1).add h2).add h3).add h4).add h5).done
  rw [v0 0 (by decide),v0 1 (by decide),v0 2 (by decide),v0 3 (by decide),v0 4 (by decide),v0 5 (by decide)] at u
  exact u

theorem Envelope.own (P : Envelope f r u v F) (T : Triangle r u v)
    (hu : 0 ≤ Jet.dot.v u) (hv : 0 ≤ Jet.dot.v v) (g : 0 ≤ F)
    (C : Caps d n k (atN p 768 0) r) (E : Lines6 z (atN p 768 0)) :
    AtFee (scOwnG f p (at56 z 2) (at56 z 3)) 2 (F*ownCharge (jetForm d n k) r u v) := by
  have a : rdS (at56 z 2) ≤ (model d n k).z.d r := E.dl.trans_le (neg_le.mp C.dl)
  have b : (model d n k).z.d r ≤ rdS (at56 z 3) := C.dh.trans_eq E.dh.symm
  rw [apay_eq]
  have V := linear P.ld P.hd ((model d n k).z.d r)
  rw [mul_comm (F*_)] at V
  rw [mul_comm P.dl,mul_comm P.dh] at V
  exact (P.main T hu hv g C).add (at_two (P.d0.iv a b) (P.d1.iv a b) V)

end
end T31.One.Lane.Fix
