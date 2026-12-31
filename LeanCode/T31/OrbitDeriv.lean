module
public import T31.OrbitReal

@[expose] public section

/-! Partial derivatives on coordinate lines. -/
namespace T31.Orbit.R
open Thomson31 Finset
noncomputable section

theorem deriv_ip {s : ℝ} {a b : ℝ → K → ℝ} {u v : K → ℝ}
    (ha : ∀ k, HasDerivAt (fun t => a t k) (u k) s)
    (hb : ∀ k, HasDerivAt (fun t => b t k) (v k) s) :
    HasDerivAt (fun t => ip (a t) (b t)) (ip u (b s) + ip (a s) v) s := by
  simp only [ip,← sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (ha k).mul (hb k)

theorem deriv_inv {s : ℝ} {a : ℝ → K → ℝ} {u : K → ℝ}
    (ha : ∀ k, HasDerivAt (fun t => a t k) (u k) s) (hn : 0 < ip (a s) (a s)) :
    HasDerivAt (fun t => inv (a t)) (-(inv (a s))^3 * ip (a s) u) s := by
  have hc : ip u (a s) = ip (a s) u := sum_congr rfl fun _ _ => mul_comm _ _
  apply (((deriv_ip ha ha).sqrt hn.ne').fun_inv (Real.sqrt_pos.mpr hn).ne').congr_deriv
  rw [hc,inv]
  ring

def line (d : Parameters) (b : A) (s : ℝ) : Parameters := Function.update d b s

theorem deriv_raw (d : Parameters) (b : A) (i : I) (s : ℝ) (k : K) :
    HasDerivAt (fun t => raw (line d b t) i k) (du b i k) s := by
  simp only [raw_apply,pick,du]
  by_cases q : code i k = b.val
  · have h : code i k < 10 := q.symm ▸ b.isLt
    have e : (⟨code i k,h⟩ : A) = b := Fin.ext q
    simp only [dif_pos h,e,if_pos q,line,Function.update_self]
    exact hasDerivAt_id' s
  · rw [if_neg q]
    by_cases h : code i k < 10
    · have e : (⟨code i k,h⟩ : A) ≠ b := fun he => q (congrArg Fin.val he)
      simp only [dif_pos h,line,Function.update_of_ne e]
      exact hasDerivAt_const _ _
    · simp only [dif_neg h]
      exact hasDerivAt_const _ _

theorem ip_pos (v : Point) (hn : v ≠ 0) : 0 < ip v v := by
  rw [← inner_ip,real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hn)

theorem deriv_pos (d : Parameters) (b : A) (i : I) (s : ℝ)
    (hn : raw (line d b s) i ≠ 0) (k : K) :
    HasDerivAt (fun t => X (line d b t) i k) (dx (line d b s) b i k) s := by
  have h := deriv_inv (a:=fun t => ⇑(raw (line d b t) i)) (deriv_raw d b i s) (ip_pos _ hn)
  simp only [inv_norm] at h
  have he (r : Parameters) (l : K) : X r i l = ‖raw r i‖⁻¹ * raw r i l := rfl
  have he' (r : Parameters) : ip (X r i) (du b i) = ‖raw r i‖⁻¹ * ip (raw r i) (du b i) := by
    simp only [ip,he,mul_sum,mul_assoc]
  simp only [he]
  apply (h.mul (deriv_raw d b i s k)).congr_deriv
  rw [dx,he',he]
  ring

theorem deriv_q (d : Parameters) (b : A) (i j : I) (s : ℝ)
    (hn : ∀ z, raw (line d b s) z ≠ 0) (hd : X (line d b s) i ≠ X (line d b s) j) :
    HasDerivAt (fun t => q (line d b t) i j) (dq (line d b s) b i j) s := by
  simp only [dq,q_eq]
  exact deriv_inv (a := fun t => dif (X (line d b t) i) (X (line d b t) j))
    (fun k => (deriv_pos d b i s (hn i) k).sub (deriv_pos d b j s (hn j) k))
    (ip_pos _ (sub_ne_zero.mpr hd))

theorem deriv_f (d : Parameters) (b : A) (i j : I) (k : K) (s : ℝ)
    (hn : ∀ z, raw (line d b s) z ≠ 0) (hd : X (line d b s) i ≠ X (line d b s) j) :
    HasDerivAt (fun t => f (line d b t) i j k) (df (line d b s) b i j k) s := by
  have a := deriv_pos d b i s (hn i)
  have c := deriv_pos d b j s (hn j)
  have diff := deriv_ip (a:=fun t => ⇑(X (line d b t) i)) (b:=fun t => ⇑(X (line d b t) j)) a c
  simpa only [f,df,Nat.cast_ofNat,Nat.reduceSub] using!
    (((deriv_q d b i j s hn hd).pow 3).mul ((c k).sub (diff.mul (a k))))

theorem deriv_F (d : Parameters) (b : A) (s : ℝ)
    (hd : IsConfiguration (X (line d b s))) (a : A) :
    HasDerivAt (fun t => F (line d b t) a) (J (line d b s) a b) s := by
  have hn (i) : raw (line d b s) i ≠ 0 := by
    intro ez
    have := hd.1 i
    simp [X,ez] at this
  unfold F row J
  apply HasDerivAt.fun_sum
  intro j _
  by_cases h : (sample a).1 = j
  · simp only [if_pos h]
    exact hasDerivAt_const _ _
  · simp only [if_neg h]
    exact deriv_f _ _ _ _ _ _ hn (hd.2.ne h)

end
end T31.Orbit.R

-- The local theorem audit includes private lemmas.
