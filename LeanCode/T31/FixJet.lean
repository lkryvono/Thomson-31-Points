module
public import T31.FixInverse

@[expose] public section
namespace T31.One.Lane.Fix
open Cert Face
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure JE (a : J) (f : Jet) (t : ℝ) (m p q : ℕ) : Prop where
  x : E a.x (f.v t) m
  v : E a.v (f.d t) p
  k : E a.k (f.dd t) q

variable {a b : J} {f g : Jet} {t : ℝ} {m n p q r s : ℕ}

theorem E.capBy {i : I} {x : ℝ} (u : E i x m) (h : |x| ≤ (n:ℝ)) : E i x n :=
  ⟨u.toEnc,h⟩

theorem E.weaken {i : I} {x : ℝ} (u : E i x m) (h : m ≤ n) : E i x n :=
  u.capBy (u.cap.trans (Nat.cast_le.mpr h))

theorem E.contained {i j : I} {x : ℝ} (u : E i x m) (h : containsI j i = true) : E j x m := by
  simp only [containsI,Bool.and_eq_true,Nat.ble_eq] at h
  exact ⟨⟨(val_mono h.1).trans u.lo,u.hi.trans (val_mono h.2)⟩,u.cap⟩

theorem JE.contained (u : JE a f t m p q) (h : containsJ b a = true) : JE b f t m p q := by
  simp only [containsJ,Bool.and_eq_true] at h
  exact ⟨u.x.contained h.1.1,u.v.contained h.1.2,u.k.contained h.2⟩

theorem JE.add (u : JE a f t m p q) (v : JE b g t n r s)
    (sm : m+n+(p+r)+(q+s) ≤ 10^44 := by decide) :
    JE (Cert.addJ a b) (f.add g) t (m+n) (p+r) (q+s) :=
  ⟨u.x.add v.x (by omega),u.v.add v.v (by omega),u.k.add v.k (by omega)⟩

theorem JE.neg (u : JE a f t m p q) (sm : m+p+q ≤ 10^44 := by decide) :
    JE (sgJ true a) (Jet.scale (-1) f) t m p q := by
  refine ⟨?_,?_,?_⟩
  · dsimp [Jet.scale]; rw [neg_one_mul]; exact u.x.neg (by omega)
  · dsimp [Jet.scale]; rw [neg_one_mul]; exact u.v.neg (by omega)
  · dsimp [Jet.scale]; rw [neg_one_mul]; exact u.k.neg (by omega)

theorem JE.mul (u : JE a f t m p q) (v : JE b g t n r s)
    (sm : m*n+(p*n+m*r)+(p+p)+(q*n+(p+p)*r+m*s) ≤ 10^44 := by decide) :
    JE (Cert.mulJ a b) (f.mul g) t (m*n) (p*n+m*r) (q*n+(p+p)*r+m*s) := by
  refine ⟨u.x.mul v.x (by omega),
    (u.v.mul v.x (by omega)).add (u.x.mul v.v (by omega)) (by omega),?_⟩
  have dbl := u.v.add u.v (by omega)
  rw [← two_mul] at dbl
  exact ((u.k.mul v.x (by omega)).add (dbl.mul v.v (by omega)) (by omega)).add
    (u.x.mul v.k (by omega)) (by omega)

theorem JE.half (u : JE a f t m p q) : JE (halve a) (Jet.scale (1/2) f) t m p q := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Cert.halve,Jet.scale,one_div,inv_mul_eq_div] using u.x.half
  · simpa only [Cert.halve,Jet.scale,one_div,inv_mul_eq_div] using u.v.half
  · simpa only [Cert.halve,Jet.scale,one_div,inv_mul_eq_div] using u.k.half

theorem JE.inv (u : JE a f t m p q) (h : big < a.x.l) (cap : 1 ≤ (n:ℝ)*f.v t)
    (sm : p + p*n^2 + (p^2+p^2) + ((p^2+p^2)*n+q) + n^2*((p^2+p^2)*n+q) ≤ 10^44 := by decide) :
    JE (inverseJ a) (Jet.recip.comp f) t n (p*n^2) (n^2*((p^2+p^2)*n+q)) := by
  have z := u.x.inv h cap
  have d := (u.v.neg (by omega)).mul z.sq (by omega)
  have w := z.sq.mul (((u.v.sq.add u.v.sq (by omega)).mul z (by omega)).sub u.k
    (by omega)) (by omega)
  refine ⟨z,?_,?_⟩
  · rw [show (Jet.recip.comp f).d t = -f.d t * ((f.v t)⁻¹)^2 by
      dsimp [Jet.comp,Jet.recip]
      rw [inv_pow]; ring]
    exact d
  · rw [show (Jet.recip.comp f).dd t = ((f.v t)⁻¹)^2 *
        (((f.d t)^2+(f.d t)^2)*(f.v t)⁻¹ - f.dd t) by
      dsimp [Jet.comp,Jet.recip]
      simp only [div_eq_mul_inv,← inv_pow]
      ring]
    exact w
end
end T31.One.Lane.Fix

-- The local theorem audit includes private lemmas.
