module
public import T31.FixJet

@[expose] public section
namespace T31.One.Lane.Fix
open Cert Face
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {a : J} {f : Jet} {t : ℝ} {m n p q r : ℕ}

def rootSlope (f : Jet) (t : ℝ) :=
  f.d t * (Real.sqrt (f.v t) + Real.sqrt (f.v t))⁻¹
def rootJet (f : Jet) : Jet :=
  ⟨fun t => Real.sqrt (f.v t), rootSlope f, fun t =>
    (f.dd t - ((rootSlope f t)^2+(rootSlope f t)^2)) *
      (Real.sqrt (f.v t) + Real.sqrt (f.v t))⁻¹⟩

theorem root_at (hf : f.At t) (h : 0 < f.v t) : (rootJet f).At t := by
  have p := Real.sqrt_pos.mpr h
  have q := add_pos p p
  have d : HasDerivAt (fun z => Real.sqrt (f.v z)) (rootSlope f t) t := by
    apply (hf.1.sqrt h.ne').congr_deriv
    rw [rootSlope,← two_mul,div_eq_mul_inv]
  refine ⟨d,?_⟩
  apply (hf.2.mul ((d.add d).inv q.ne')).congr_deriv
  simp only [rootJet,rootSlope,Pi.add_apply,Pi.inv_apply,div_eq_mul_inv,← inv_pow]
  ring

theorem JE.root {k : I} (u : JE a f t m p q) (ok : rootOK a.x k = true)
    (bound : Real.sqrt (f.v t) ≤ (r:ℝ))
    (cap : 1 ≤ (n:ℝ)*(Real.sqrt (f.v t)+Real.sqrt (f.v t)))
    (sm : r+r+p*n+(q+((p*n)^2+(p*n)^2))+(q+((p*n)^2+(p*n)^2))*n ≤ 10^44 := by decide) :
    JE (rootJ a k) (rootJet f) t r (p*n) ((q+((p*n)^2+(p*n)^2))*n) := by
  obtain ⟨l,pos,d⟩ := u.x.toEnc.root ok
  have D : E k (Real.sqrt (f.v t)) r := ⟨d,by rw [abs_of_pos (Real.sqrt_pos.mpr pos)];exact bound⟩
  have h : big < (iod k).l := by
    change big < k.l+k.l-big
    omega
  have v := (D.add D (by omega)).inv h cap
  have w := u.v.mul v (by omega)
  exact ⟨D,w,(u.k.sub (w.sq.add w.sq (by omega)) (by omega)).mul v (by omega)⟩

theorem zero : E ⟨big,big⟩ 0 0 := by
  constructor
  · constructor <;> simp [val]
  simp
theorem JE.fixed (c : ℕ) (t : ℝ) (cap : (c:ℝ)/scale ≤ (m:ℝ)) :
    JE (Cert.fixed c) (Jet.constant (c/scale)) t m 0 0 := by
  have d : E (iv c c) ((c:ℝ)/scale) m :=
    E.iv _ _ le_rfl le_rfl (by rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) scale_pos.le)];exact cap)
  exact ⟨d,zero,zero⟩
end
end T31.One.Lane.Fix

-- The local theorem audit includes private lemmas.
