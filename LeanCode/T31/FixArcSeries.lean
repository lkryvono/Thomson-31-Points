module
public import T31.FixSquare
public import T31.Arc4

@[expose] public section
namespace T31.One.Lane.Fix
open Cert Face Real
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b : I} {x : ℝ}

def quotient (a : I) (j : ℕ) :=
  iv ((a.l-big)/j) ((a.h+j-big-1)/j)

theorem term (u : E a x 1) (p : 0 ≤ x) {j : ℕ} (h : 0 < j) : E (quotient a j) (x/j) 1 := by
  have t := (Nat.cast_pos (α:=ℝ)).mpr h
  have m : (1:ℝ) ≤ j := by exact_mod_cast h
  have l := u.lo
  have r := u.hi
  rw [val,div_le_iff₀ scale_pos] at l
  rw [val,le_div_iff₀ scale_pos] at r
  have c : big ≤ a.h := by
    exact Nat.cast_le.mp (sub_nonneg.mp ((mul_nonneg p scale_pos.le).trans r))
  apply E.iv
  · rw [div_le_div_iff₀ scale_pos t]
    exact (floor_le (a.l-big) j).trans (sub_lo (mul_nonneg p scale_pos.le) l)
  · rw [div_le_div_iff₀ t scale_pos]
    have w := le_ceil (a.h-big) j h
    rw [show a.h-big+(j-1) = a.h+j-big-1 by omega,Nat.cast_sub c] at w
    exact r.trans w
  rw [abs_div,abs_of_pos t,div_le_iff₀ t,Nat.cast_one,one_mul]
  exact u.cap.trans (by simpa using m)

theorem term_power {j : ℕ} (h : 0 < j) (u : E a (x^j) 1) (p : 0 ≤ x) :
    E (quotient a j) (T31.One.mon j x) 1 :=
  term u (pow_nonneg p j) h

theorem remainder (p : 0 ≤ x) (q : x ≤ 1/2) :
    E (iv 0 1) (arctan x - poly 10 x) 1 := by
  obtain ⟨l,r⟩ := poly_bounds p 10
  have c : T31.One.mon (4*10+1) x ≤ 1/scale := by
    have d := pow_le_pow_left₀ p q 41
    norm_num [T31.One.mon,scale]
    linarith
  have s := sub_nonneg.mpr l
  refine E.iv _ _ ?_ ?_ ?_
  · simpa only [Nat.cast_zero,zero_div] using s
  · rw [Nat.cast_one];linarith
  · rw [abs_of_nonneg s,Nat.cast_one]
    linarith only [c,r,show 1/scale ≤ 1 by norm_num [scale]]

theorem series (p : 0 ≤ x) (q : x ≤ 1/2) (sq : E b (x^2) 1)
    (n k : ℕ) (e : n+k=10) (u : E a (x^(4*k+1)) 1) :
    E (atanSum b (2*n) a) (arctan x - poly k x) (2*n+1) := by
  induction n generalizing k a with
  | zero =>
    have w : k = 10 := by omega
    subst k
    exact remainder p q
  | succ n ih =>
    have r : 39-2*(2*n+1) = 4*k+1 := by omega
    have s : 39-2*(2*n) = 4*k+3 := by omega
    have bits : Nat.testBit (4*k+1) 1 = false ∧ Nat.testBit (4*k+3) 1 = true := by
      have hk : k < 10 := by omega
      interval_cases k <;> decide
    have t : E (Cert.mulI a b) (x^(4*k+3)) 1 := by
      rw [show 4*k+3 = (4*k+1)+2 by omega,pow_add]
      exact u.mul sq
    have z : E (Cert.mulI (Cert.mulI a b) b) (x^(4*(k+1)+1)) 1 := by
      rw [show 4*(k+1)+1 = (4*k+3)+2 by omega,pow_add]
      exact t.mul sq
    have d := ih (k+1) (by omega) z
    have v := term_power (by omega : 0<4*k+1) u p
    have w := (term_power (by omega : 0<4*k+3) t p).neg
    have j := v.add (w.add d (by omega)) (by omega)
    rw [show 2*(n+1)=2*n+1+1 by omega,atanSum,atanSum]
    simp only [show Nat.sub 39 (Nat.mul 2 (2*n+1)) = 4*k+1 from r,
      show Nat.sub 39 (Nat.mul 2 (2*n)) = 4*k+3 from s,bits.1,bits.2,sgI,cond_true,cond_false]
    rw [show 2*n+1+1+1 = 1+(1+(2*n+1)) by omega,
      show arctan x - poly k x = T31.One.mon (4*k+1) x + (-T31.One.mon (4*k+3) x +
        (arctan x-poly (k+1) x)) by rw [poly];ring]
    exact j
end
end T31.One.Lane.Fix

-- The local theorem audit includes private lemmas.
