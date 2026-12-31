module
public import T31.Dstep

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace T31.One.Z
open Zonal Cert.Z
noncomputable section

def Truth (u r n : ℕ) (f : Test) : Prop :=
  ∃ d p q a b : ℕ, 0 < d ∧ f d p q a b = true ∧
    (p:ℝ)-q = d * Z n 0 ((r:ℝ)/u) ∧
    (a:ℝ)-b = d * (u:ℝ)^2 * P2 n ((r:ℝ)/u)

theorem downProof {n u r : ℕ} (f : Test) (hu : 0 < u) (hr : r ≤ 2*u)
    (k d p q a b : ℕ) (hd : 0 < d) (hk : k < n)
    (hp : (p:ℝ) - q = d * Z n (k+1) ((r:ℝ)/u))
    (ha : (a:ℝ) - b = d * Z n (k+2) ((r:ℝ)/u))
    (test : down u (r*r) n f (k+1) d p q a b = true) : Truth u r n f := by
    have H : r*r ≤ 2*epsD u := by unfold epsD; nlinarith
    have A : (epsD u:ℝ)*(1-arg ((r:ℝ)/u))=((r*r:ℕ):ℝ) := by
      unfold arg epsD; push_cast; field_simp; ring
    have e := downAlg hk hu H _ A hp ha
    let t := facD u n k
    let i := posD u (r*r) k p q b
    let j := posD u (r*r) k q p a
    have tp : 0 < t := by
      change 0 < epsD u * epsD u * ((n-k)*(n+k+1))
      have l : 0 < n-k := by omega
      unfold epsD
      positivity
    rw [down] at test
    change (bif Nat.beq k 0 then f (d*t) i j ((r*r*a+u*u*q)*t) ((r*r*b+u*u*p)*t)
      else down u (r*r) n f k (d*t) i j (p*t) (q*t)) = true at test
    cases k with
    | zero => exact ⟨_,_,_,_,_,Nat.mul_pos hd tp,test,e,endAlg hu hp ha⟩
    | succ k =>
      apply downProof f hu hr k (d*t) i j (p*t) (q*t) (Nat.mul_pos hd tp) (by omega) e _ test
      push_cast
      linear_combination (t:ℝ)*hp
termination_by k

theorem compute_sound {u r n : ℕ} {f : Test} (hu : 0 < u) (hr : r ≤ 2*u) (hn : 0 < n)
    (t : compute u r n f = true) : Truth u r n f := by
  cases n with
  | zero => omega
  | succ k =>
    have pos := den_pos (k+1)
    apply downProof f hu hr k (topD (k+1)) (topN (k+1) (k+1)) 0 0 0
      (by exact_mod_cast pos) (Nat.lt_succ_self k) _ _ t
    · rw [top_real,Z,D_eq_top,D_eq_top,Nat.cast_zero,sub_zero]
    rw [Z,D_hi (by omega),mul_zero,sub_self]
end
end T31.One.Z
