module
public import T31.Oct4
public import T31.Bit4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Cert
noncomputable section

theorem rowBelowTop {a b c : ℕ} {x : ℕ → ℕ} {k : ℕ} (hk : k<8) :
    x k ≤ octN a b c x 6 := by
  let y := fun j => (octN a b c x j:ℝ)
  let u := fun j => (x j:ℝ)
  have v : Oct a b c u y := scalar_oct a b c x
  have t {p q r s : ℝ} (h : SupportsQuad p q r s) : q ≤ s ∧ r ≤ s := max_le_iff.mp h.1
  have f : u k ≤ y 6 := by
    interval_cases k
    · exact (t v.q0).1.trans ((t v.q4).1.trans (t v.q6).1)
    · exact (t v.q0).2.trans ((t v.q4).1.trans (t v.q6).1)
    · exact (t v.q1).1.trans ((t v.q4).2.trans (t v.q6).1)
    · exact (t v.q1).2.trans ((t v.q4).2.trans (t v.q6).1)
    · exact (t v.q2).1.trans ((t v.q5).1.trans (t v.q6).2)
    · exact (t v.q2).2.trans ((t v.q5).1.trans (t v.q6).2)
    · exact (t v.q3).1.trans ((t v.q5).2.trans (t v.q6).2)
    exact (t v.q3).2.trans ((t v.q5).2.trans (t v.q6).2)
  exact Nat.cast_le.mp f

theorem ceiling_sub (n m : ℕ) :
    ((n:ℝ)-m)/scale ≤ ((↑((n+99999999999-m)/unit)):ℝ) := by
  rcases le_total m n with h|h
  · have c := ceil_div (n-m) (show 0<unit by decide)
    rw [Nat.cast_sub h,unit_scale,show n-m+(unit-1)=n+99999999999-m by unfold unit;omega] at c
    exact c
  exact le_trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr h))
    scale_pos.le) (Nat.cast_nonneg _)

def priceWord (x : ℕ) := (↑(x >>> 104):ℝ)
def supportWord (x : ℕ) := (↑(atN (x >>> 40) 64 0):ℝ) - off
def betaCost (z v x : ℕ) :=
  priceWord x + (z:ℝ)/scale * (supportWord x + v)

theorem scalar_price {p : TP} {v z a i k : ℕ} {d : Bool}
    (pass : price13 p v z a i k d < bad) :
    let x := atN p.values 168 (atN v 13 i)
    atN x 40 0 = k + 68719476736 ∧
    (if d then (off:ℝ) + supportWord x + a else betaCost z a x) ≤ (price13 p v z a i k d:ℝ) := by
  let x := atN p.values 168 (atN v 13 i)
  by_cases h : atN x 40 0 = k+68719476736
  · refine ⟨h,?_⟩
    have e : Nat.beq (atN x 40 0) (Nat.add k 68719476736) = true := Nat.beq_eq.mpr h
    let l := atN (x >>> 40) 64 0
    change (if d then (off:ℝ) + supportWord x + a else betaCost z a x) ≤ _
    unfold price13
    rw [Lane.force_id,e,Bool.cond_true]
    cases d with
    | true =>
      change (off:ℝ)+((l:ℝ)-off)+a ≤ ((l+a:ℕ):ℝ)
      rw [Nat.cast_add];linarith
    | false =>
      rw [Bool.cond_false]
      by_cases hz : z=0
      · subst z
        simp [betaCost,priceWord,x,Nat.shiftRight_eq']
      rw [show Nat.beq z 0 = false from Bool.eq_false_iff.mpr (fun w => hz (Nat.beq_eq.mp w)),Bool.cond_false]
      refine le_trans ?_ (ceiling_sub ((x >>> 104)*unit+z*(l+a)) (z*off))
      simp only [Bool.false_eq_true,if_false,betaCost,priceWord,supportWord,Nat.cast_add,Nat.cast_mul,unit_scale]
      unfold l scale
      linarith
  have e : Nat.beq (atN x 40 0) (Nat.add k 68719476736) = false :=
    Bool.eq_false_iff.mpr (fun w => h (Nat.beq_eq.mp w))
  unfold price13 at pass
  rw [Lane.force_id,e,Bool.cond_false] at pass
  exact (Nat.lt_irrefl _ pass).elim
end
end T31.One
