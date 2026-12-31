module
public import T31.MixedProof
public import T31.MixNat

@[expose] public section

namespace T31.Labels.Mix
open Plain (Table offset)
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

def Nonneg (b : Vec) : Prop := 0 ≤ b.a ∧ 0 ≤ b.b ∧ 0 ≤ b.c ∧ 0 ≤ b.d

theorem nonneg {P : Rates} {p T} (h : TableOK P p T) : Nonneg P.B := by
  obtain ⟨a,b,c,d⟩ := h.bounded 1 (by norm_num)
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (abs_nonneg _).trans a
  · exact_mod_cast (abs_nonneg _).trans b
  · exact_mod_cast (abs_nonneg _).trans c
  · exact_mod_cast (abs_nonneg _).trans d

theorem delta_eq (x y : ℕ) : delta x y = ((x:ℤ)-y).natAbs := by
  unfold delta
  omega

def readVec (v : ℕ) : Vec := ⟨coord v,coord (v >>> 40),coord (v >>> 80),coord (v >>> 120)⟩

theorem drift_eq (m x y : ℕ) (r : Bool) :
    drift m x (y%radix) r = ((Int.ofNat x - m) - if r then -coord y else coord y).natAbs := by
  cases r <;> simp only [drift,coord,radix,pivot,Int.ofNat_eq_natCast,Bool.false_eq_true,if_false,if_true] <;> unfold delta <;> omega

theorem error_eq {B : Vec} (h : Nonneg B) (z m v : ℕ) (r : Bool) :
    (error B z m v r:ℤ) = debit B (take z m).e (if r then neg (readVec v) else readVec v) := by
  rcases h with ⟨a,b,c,d⟩
  simp only [error,drift_eq,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg a,Int.toNat_of_nonneg b,
    Int.toNat_of_nonneg c,Int.toNat_of_nonneg d]
  cases r <;> rfl

theorem dev_eq (p : Table) (h : Nonneg p.B) (w : Record) (z i j k : ℕ) :
    (dev p.B w z i j k:ℤ) = penalty p.rates (dense w) i j k (take z w.D) := by
  simp only [dev,penalty,delta_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Guide.arrow]
  split
  · rw [error_eq h];rfl
  · split
    · rw [error_eq h];rfl
    · rw [error_eq h];rfl

theorem gain_eq (p : Table) (h : Nonneg p.B) (w : Record) (t : Trio) (u : Acc) (a : u.mass = w.D) :
    (gross p w t u:ℤ) - loss p w t u = gain p.rates (dense w) t (unpack u) := by
  simp only [gross,loss,gain,unpack,a,Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,dev_eq p h]
  ring

theorem scan_eq (p : Table) (h : Nonneg p.B) (w : Record) (ts : List Trio) (l : ℕ)
    (ok : (scan p w ts l).ok = true) :
    (run p (dense w) ts l).ok = true ∧
    balance (scan p w ts l) = (run p (dense w) ts l).val := by
  induction ts generalizing l with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    simp only [scan,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨a,b⟩ := ih _ ok.2
    constructor
    · simp only [run,Bool.and_eq_true,beq_iff_eq]
      exact ⟨ok.1,a⟩
    · simp only [scan,run,← b,← gain_eq p h w t _ ok.1.2,balance,Int.ofNat_eq_natCast,Nat.cast_add]
      ring

theorem priced_deletes {p : Table} {w : Record} (ok : priced p w = true) : Deletes p.rates w.code := by
  intro price T hp
  simp only [priced,Bool.and_eq_true,decide_eq_true_eq] at ok
  have a := scan_eq p (nonneg hp) w _ _ ok.1
  rw [a.2] at ok
  have u : check p (dense w) w.code w.l = true := by
    simp only [check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨a.1,ok.2⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at u
  intro Y A σ g b r
  apply checked hp g b r (g := dense w) (l := w.l)
  have e := run_eq p _ u.2.2.1 _ _ u.1
  simp only [Labels.check,Bool.and_eq_true,decide_eq_true_eq,← e]
  exact ⟨u.1,u.2.1,u.2.2.2⟩
end T31.Labels.Mix

-- The local theorem audit includes private lemmas.
