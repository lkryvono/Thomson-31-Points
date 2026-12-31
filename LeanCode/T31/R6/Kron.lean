module
public import T31.R6.Outer
public import T31.CAP.Core.PackedLemmas

@[expose] public section

/-! Exact simultaneous sign test for Bernstein coefficients. -/
namespace T31.Rims.Kron
open Two CAP
set_option maxHeartbeats 1400000
def mass : Poly → ℕ
  | [] => 0
  | a::p => Nat.add a.natAbs (mass p)

theorem mass_add (p q : Poly) : mass (Two.add p q) ≤ mass p + mass q := by
  induction p generalizing q with
  | nil => simp [mass,Two.add]
  | cons a p ih =>
    cases q with
    | nil => simp [mass,Two.add]
    | cons b q =>
      simp only [Two.add,mass]
      exact (Nat.add_le_add (Int.natAbs_add_le a b) (ih q)).trans_eq (by change _+_ = (a.natAbs+mass p)+(b.natAbs+mass q);ac_rfl)

theorem mass_scale (a : ℤ) (p : Poly) : mass (smul a p) = a.natAbs * mass p := by
  induction p with
  | nil => simp [mass,smul]
  | cons b p ih =>
    change (a*b).natAbs + mass (smul a p) = a.natAbs * (b.natAbs + mass p)
    rw [Int.natAbs_mul,ih,Nat.mul_add]

theorem mass_mul (p q : Poly) : mass (Two.mul p q) ≤ mass p * mass q := by
  induction p with
  | nil => simp [Two.mul,mass]
  | cons a p ih =>
    rw [Two.mul]
    apply (mass_add _ _).trans
    rw [mass_scale]
    change _ + (0 + mass (Two.mul p q)) ≤ (a.natAbs + mass p) * mass q
    rw [zero_add,Nat.add_mul]
    exact Nat.add_le_add_left ih _

theorem mass_hom (p a b : Poly) {m : ℕ} (ha : mass a ≤ m) (hb : mass b ≤ m) :
    mass (hom a b p).1 ≤ mass p * m^p.length ∧ mass (hom a b p).2 ≤ m^p.length := by
  induction p with
  | nil => simp [hom,mass]
  | cons c p ih =>
    have h := (mass_mul b (hom a b p).2).trans (Nat.mul_le_mul hb ih.2)
    rw [List.length_cons,pow_succ']
    refine ⟨?_,h⟩
    simp only [hom]
    apply (mass_add _ _).trans
    rw [mass_scale]
    change _ ≤ (c.natAbs+mass p) * _
    rw [Nat.add_mul]
    apply Nat.add_le_add (Nat.mul_le_mul_left _ h)
    apply (mass_mul _ _).trans
    exact (Nat.mul_le_mul ha ih.1).trans_eq (by ac_rfl)

def val (z : ℤ) : Poly → ℤ
  | [] => 0
  | a::p => a + z * val z p

theorem val_eq (p : Poly) (z : ℤ) : ev p (z:ℝ) = val z p := by
  induction p with
  | nil => simp [val]
  | cons a p ih => simp [val,ih]

def expand (a b : ℤ) : Poly → ℤ × ℤ
  | [] => (0,1)
  | c::p =>
    let t := expand a b p
    let d := b * t.2
    (c*d + a*t.1,d)

theorem expand_ok (a b p : Poly) (x : ℤ) :
    let k := expand (val x a) (val x b) p
    val x (hom a b p).1 = k.1 ∧ val x (hom a b p).2 = k.2 := by
  induction p with
  | nil => simp [expand,hom,val]
  | cons c p ih =>
    simp only [expand,hom]
    constructor
    · apply Int.cast_injective (α:=ℝ)
      rw [← val_eq,ev_add,ev_smul,ev_mul,ev_mul]
      simp only [val_eq,ih.1,ih.2,Int.cast_add,Int.cast_mul]
    · apply Int.cast_injective (α:=ℝ)
      rw [← val_eq,ev_mul]
      simp only [val_eq,ih.2,Int.cast_mul]

theorem unpack {a b : ℤ} {q x : ℕ}
    (h : a.natAbs < q) (e : a + (↑(2*q):ℤ)*b = x) (lo : x%(2*q)<q) :
    0 ≤ a ∧ b = ↑(x/(2*q)) := by
  have split : ((x%(2*q):ℕ):ℤ) + (↑(2*q):ℤ) * ↑(x/(2*q)) = x := by
    exact_mod_cast Nat.mod_add_div x (2*q)
  have eq : b = ↑(x/(2*q)) := by
    have pos : (0:ℤ) ≤ ↑(2*q) := by positivity
    rcases lt_trichotomy b (↑(x/(2*q)):ℤ) with l | l | l
    · have h₁ := mul_le_mul_of_nonneg_left (show b+1 ≤ (↑(x/(2*q)):ℤ) by omega) pos
      rw [mul_add,mul_one] at h₁
      omega
    · exact l
    · have h₁ := mul_le_mul_of_nonneg_left (show (↑(x/(2*q)):ℤ)+1 ≤ b by omega) pos
      rw [mul_add,mul_one] at h₁
      omega
  rw [eq] at e
  exact ⟨by omega,eq⟩

theorem signs (p : Poly) {n k : ℕ} (sm : mass p < 2^k)
    (e : val (2^(k+1)) p = n) (slots : ∀ i, slot (k+1) n i < 2^k) :
    (p.all fun c => decide (0 ≤ c)) = true := by
  induction p generalizing n with
  | nil => rfl
  | cons a p ih =>
    change a.natAbs + mass p < _ at sm
    rw [val] at e
    have t := slots 0
    rw [slot_eq,mul_zero,pow_zero,Nat.div_one,pow_succ'] at t
    have w : (2:ℤ)^(k+1) = ↑(2*2^k:ℕ) := by simp [pow_succ']
    have pair := unpack (Nat.lt_of_add_right_lt sm) (by rwa [w] at e) t
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨pair.1,ih (n:=n/(2*2^k)) (by omega) (by rw [w];exact pair.2) ?_⟩
    intro i
    have z := slot_div (k+1) n 1 i
    rw [mul_one,pow_succ'] at z
    rw [z]
    apply slots
end T31.Rims.Kron
