module
public import T31.R6.Kron

@[expose] public section
namespace T31.Rims.Kron
open CAP Two
set_option maxHeartbeats 1000000

def clean (k n m : ℕ) :=
  Nat.beq (n >>> ((k+1)*m)) 0 && Nat.beq (n &&& ((2^k) * ones (k+1) m)) 0

theorem clean_ok {k n m : ℕ} (h : clean k n m = true) :
    ∀ i, slot (k+1) n i < 2^k := by
  simp only [clean,Bool.and_eq_true,Nat.beq_eq] at h
  have hn := lt_of_shiftRight_eq_zero h.1
  intro i
  by_cases e : i < m
  · apply slots_lt_of_and_hi (k+1) k m (slot (k+1) n) (by omega) (fun j _ => slot_lt _ _ _) _ i e
    rw [packSum_slot _ _ _ hn,← ones_eq _ _ (by omega),show 2^(k+1)-2^k = 2^k by rw [pow_succ];omega]
    exact h.2
  have q : n < 2^((k+1)*i) := lt_of_lt_of_le hn
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (le_of_not_gt e)))
  rw [slot_eq,Nat.div_eq_of_lt q,Nat.zero_mod]
  exact Nat.two_pow_pos _

def pass (p : Poly) (k : ℕ) (a b d : ℤ) :=
  let z : ℤ := 2^(k+1)
  let m := Nat.max (a.natAbs + b.natAbs) (d.natAbs+d.natAbs)
  let c := (expand (a+z*b) (d+z*d) p).1
  Nat.blt (mass p * m^p.length) (2^k) && decide (0 ≤ c) && clean k c.toNat (p.length+1)

theorem pass_ok {p : Poly} {k : ℕ} {a b d : ℤ} (h : pass p k a b d = true) :
    ((hom [a,b] [d,d] p).1.all fun c => decide (0 ≤ c)) = true := by
  let m := max (a.natAbs + b.natAbs) (d.natAbs+d.natAbs)
  have x : mass [a,b] ≤ m := by simp [m,mass]
  have y : mass [d,d] ≤ m := by simp [m,mass]
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq,Nat.blt_eq] at h
  have l := (expand_ok [a,b] [d,d] p (2^(k+1))).1
  simp only [val,mul_zero,add_zero] at l
  exact signs _ ((mass_hom p _ _ x y).1.trans_lt h.1.1)
    (l.trans (Int.toNat_of_nonneg h.1.2).symm) (clean_ok h.2)

def test (p : Poly) (k : ℕ) (d : ℤ) : ℤ → List ℤ → Bool
  | a, [] => decide (0 ≤ (expand a d p).1)
  | a, b::l => pass p k a b d && test p k d b l

theorem test_ok {p : Poly} {k : ℕ} {d : ℤ} (hd : 0 < d) {a : ℤ} {l : List ℤ}
    (h : test p k d a l = true) {x : ℝ} (h0 : (a : ℝ) ≤ d * x) (h1 : d * x ≤ last a l) :
    0 ≤ ev p x := by
  have d0 : (0 : ℝ) < d := Int.cast_pos.mpr hd
  induction l generalizing a with
  | nil =>
    have e : (a : ℝ) = d*x := le_antisymm h0 h1
    have q := (expand_ok [a] [d] p 0).1
    simp only [val,zero_mul,add_zero] at q
    have p0 : 0 ≤ val 0 (hom [a] [d] p).1 := by rw [q];exact of_decide_eq_true h
    have f : 0 ≤ ev (hom [a] [d] p).1 ((0:ℤ):ℝ) := by
      rw [val_eq];exact Int.cast_nonneg p0
    rw [hom_fst [a] [d] p _ (y:=x) (by simp [e])] at f
    simp only [ev_cons,ev_nil,mul_zero,add_zero] at f
    exact nonneg_of_mul_nonneg_right f (by positivity)
  | cons b l ih =>
    rw [test,Bool.and_eq_true] at h
    rcases lt_or_ge (d * x) (b : ℝ) with g | g
    · have hy : 0 ≤ (d * x - a) / (b - d * x) := div_nonneg (by linarith) (by linarith)
      have f := ev_nonneg (pass_ok h.1) hy
      rw [hom_fst [a, b] [d, d] p _ (y := x) (by
        have : (b : ℝ) - d * x ≠ 0 := by linarith
        simp only [ev_cons, ev_nil]; field_simp; ring)] at f
      have q : 0 < ev [d, d] ((d * x - a) / (b - d * x)) := by
        simp only [ev_cons, ev_nil]; positivity
      exact nonneg_of_mul_nonneg_right f (by positivity)
    · exact ih h.2 g h1
end T31.Rims.Kron
