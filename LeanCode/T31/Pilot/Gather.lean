module
public import T31.Pilot.Dictionary
@[expose] public section
noncomputable section
namespace T31.Search.Packed.Pilot.Dictionary
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace Gather40
def units (n : Nat) := (2^(40*n)-1)/1099511627775

theorem unitsExact (n : Nat) :
    2^(40*n) = 1099511627775 * units n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold units
    rw [Nat.mul_succ,Nat.pow_add,ih]
    omega

theorem unitsBound (n : Nat) : units n < 2^(40*n) := by
  rw [unitsExact]; omega

theorem unitsAdd (a b : Nat) : units (a+b) = 2^(40*a)*units b + units a := by
  have h := unitsExact (a+b)
  rw [Nat.mul_add,Nat.pow_add,unitsExact b,Nat.mul_add,Nat.mul_one,
    Nat.mul_left_comm _ 1099511627775,unitsExact a] at h
  rw [unitsExact a]
  omega

theorem unitsBit (n i j : Nat) (hj : j < 40) :
    (units n).testBit (40*i+j) = (decide (i<n) && decide (j = 0)) := by
  induction n generalizing i with
  | zero => change (0 : Nat).testBit _ = _; simp
  | succ n ih =>
    rw [Nat.add_comm n 1,unitsAdd,Nat.testBit_two_pow_mul_add _ (unitsBound 1)]
    cases i with
    | zero =>
      rw [if_pos (by omega)]
      change (1 : Nat).testBit (40*0+j) = _
      rw [Nat.mul_zero,Nat.zero_add,decide_eq_true (by omega),Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_eq]
    | succ i =>
      rw [if_neg (by omega),show 40*(i+1)+j-40*1 = 40*i+j by omega,ih]
      rw [Nat.add_comm 1 n]
      simp
def Sparse (m : Nat) : Prop :=
  ∀ i j, 0 < j → j < 40 → m.testBit (40*i+j) = false

theorem sparseMask {m : Nat} (h : Sparse m) (x : Nat) : Sparse (m &&& x) := by
  intro i j pos lt
  simp [h i j pos lt]

-- Multiplication broadcasts the selected bit into exactly k adjacent digits.
theorem spreadBits {m : Nat} (s : Sparse m) {k : Nat} (le : k ≤ 40)
    (i j : Nat) (lt : j < 40) :
    (m * (2^k-1)).testBit (40*i+j) = (m.testBit (40*i) && decide (j < k)) := by
  induction i generalizing m with
  | zero =>
    have first : m%2^40 = (m.testBit 0).toNat := by
      apply Nat.eq_of_testBit_eq
      intro q
      rw [Nat.testBit_mod_two_pow,Nat.testBit_bool_toNat]
      by_cases z : q = 0
      · subst q; simp
      · by_cases low : q < 40
        · have e := s 0 q (by omega) low
          simp at e
          simp [e,z]
        · simp [z,low]
    have ltMask : 2^k-1 < (2:Nat)^40 := by
      have := Nat.pow_le_pow_right (n:=2) (by decide) le
      omega
    have modBit := Nat.testBit_mod_two_pow (m * (2^k-1)) 40 j
    rw [decide_eq_true lt,Bool.true_and] at modBit
    rw [Nat.mul_zero,Nat.zero_add,← modBit,Nat.mul_mod,first,Nat.mod_eq_of_lt ltMask]
    cases m.testBit 0 with
    | false => simp
    | true =>
      simp only [Bool.toNat_true,Nat.one_mul,Nat.mod_eq_of_lt ltMask,Nat.testBit_two_pow_sub_one,
        Bool.true_and]
  | succ i ih =>
    have bound : m%2^40 < 2 := by
      apply Nat.lt_of_not_ge
      intro h
      obtain ⟨q,hq,bit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (n:=1) h
      rw [Nat.testBit_mod_two_pow,Bool.and_eq_true_iff] at bit
      have qlt := of_decide_eq_true bit.1
      have no := s 0 q hq qlt
      simp only [Nat.mul_zero,Nat.zero_add] at no
      exact Bool.false_ne_true (no.symm.trans bit.2)
    have small : m%2^40 * (2^k-1) < 2^40 := by
      have ple := Nat.pow_le_pow_right (n:=2) (by decide) le
      have cases' : m%2^40=0 ∨ m%2^40=1 := by omega
      rcases cases' with eq|eq <;> rw [eq] <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega
    have e : m*(2^k-1) = 2^40 * (m/2^40 * (2^k-1)) + m%2^40 * (2^k-1) := by
      rw [← Nat.mul_assoc,← Nat.add_mul,Nat.div_add_mod]
    have tail : Sparse (m/2^40) := by
      intro a b p l
      rw [Nat.testBit_div_two_pow,show 40*a+b+40 = 40*(a+1)+b by omega]
      exact s _ _ p l
    rw [e,Nat.testBit_two_pow_mul_add _ small,if_neg (by omega),
        show 40*(i+1)+j-40=40*i+j by omega,ih tail,Nat.testBit_div_two_pow,Nat.mul_succ]

-- In one step the output lane reads itself or the lane d positions to the right.
-- All reads of a lane use the same source, and out-of-range reads are disabled.
def selectors (n d s h : Nat) :=
  Nat.land (units (Nat.sub n d)) (Nat.shiftRight h s)

def stage (n d s h x : Nat) :=
  Nat.xor x (Nat.land (Nat.mul (selectors n d s h) 1099511627775)
    (Nat.xor x (Nat.shiftRight x (Nat.mul 40 d))))

def collect (n h y : Nat) (levels : Nat) :=
  Nat.rec (motive:=fun _ => Nat) y (fun s x => stage n (Nat.shiftLeft 1 s) s h x) levels

theorem single (n d s h x : Nat) : Sub 40 (stage n d s h x) n x n := by
  intro i hi
  let m := selectors n d s h
  have sp : Sparse m := by
    apply sparseMask
    intro k j pos lt
    rw [unitsBit _ _ _ lt,decide_eq_false (by omega : ¬ j=0),Bool.and_false]
  have opt : m.testBit (40*i)=true → i+d<n := by
    intro on
    change ((units (n-d)) &&& (h >>> s)).testBit (40*i)=true at on
    rw [Nat.testBit_and,Bool.and_eq_true_iff] at on
    have q := on.1
    have a := unitsBit (n-d) i 0 (by decide)
    simp only [Nat.add_zero,decide_true,Bool.and_true] at a
    rw [a] at q
    have := of_decide_eq_true q
    omega
  by_cases take : m.testBit (40*i)=true
  · refine ⟨i+d,opt take,?_⟩
    intro b hb
    change (x ^^^ ((m * (2^40-1)) &&& (x ^^^ (x >>> (40*d))))).testBit (40*i+b)=_
    rw [Nat.testBit_xor,Nat.testBit_and,spreadBits sp (Nat.le_refl 40) _ _ hb,
      take,decide_eq_true hb,Bool.and_true,Bool.true_and,Nat.testBit_xor,
      Nat.testBit_shiftRight,show 40*d+(40*i+b)=40*(i+d)+b by omega]
    simp
  · refine ⟨i,hi,?_⟩
    intro b hb
    change (x ^^^ ((m * (2^40-1)) &&& (x ^^^ (x >>> (40*d))))).testBit (40*i+b)=_
    rw [Nat.testBit_xor,Nat.testBit_and,spreadBits sp (Nat.le_refl 40) _ _ hb,
      Bool.eq_false_iff.mpr take,Bool.false_and,Bool.false_and,Bool.xor_false]

theorem trace (n h y l : Nat) : Sub 40 (collect n h y l) n y n := by
  induction l with
  | zero => exact fun i hi => ⟨i,hi,fun _ _ => rfl⟩
  | succ l ih =>
    intro i hi
    obtain ⟨j,hj,b⟩ := single n (1 <<< l) l h (collect n h y l) i hi
    obtain ⟨k,hk,c⟩ := ih j hj
    exact ⟨k,hk,fun a ha => (b a ha).trans (c a ha)⟩

def good (x m y n h l : Nat) :=
  Nat.ble m n && Nat.beq (Nat.land (collect n h y l) (mask31 (Nat.mul 40 m))) x

theorem matched {x m y n h l : Nat} (ok : good x m y n h l=true) : Sub 40 x m y n := by
  unfold good at ok
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
  intro i hi
  obtain ⟨j,hj,a⟩ := trace n h y l i (Nat.lt_of_lt_of_le hi ok.1)
  refine ⟨j,hj,fun b hb => ?_⟩
  have mask : mask31 (Nat.mul 40 m)=2^(40*m)-1 := by
    change (1 <<< (40*m))-1=_
    rw [Nat.shiftLeft_eq,Nat.one_mul]
  have eq : collect n h y l &&& (2^(40*m)-1)=x := by rw [←mask]; exact ok.2
  rw [←eq,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    decide_eq_true (by omega),Bool.and_true]
  exact a b hb
end Gather40
namespace Gather64
open T31.Net

-- In one step the output lane reads itself or the lane d positions to the right.
-- All reads of a lane use the same source, and out-of-range reads are disabled.
def selectors (n d s h : Nat) :=
  Nat.land (units (Nat.sub n d)) (Nat.shiftRight h s)

def stage (n d s h x : Nat) :=
  Nat.xor x (Nat.land (Nat.mul (selectors n d s h) 18446744073709551615)
    (Nat.xor x (Nat.shiftRight x (Nat.mul 64 d))))

def collect (n h y : Nat) (levels : Nat) :=
  Nat.rec (motive:=fun _ => Nat) y (fun s x => stage n (Nat.shiftLeft 1 s) s h x) levels

theorem single (n d s h x : Nat) : Sub 64 (stage n d s h x) n x n := by
  intro i hi
  let m := selectors n d s h
  have sp : Sparse m := by
    apply sparseMask
    intro k j pos lt
    rw [unitsBit _ _ _ lt,decide_eq_false (by omega : ¬ j=0),Bool.and_false]
  have opt : m.testBit (64*i)=true → i+d<n := by
    intro on
    change ((units (n-d)) &&& (h >>> s)).testBit (64*i)=true at on
    rw [Nat.testBit_and,Bool.and_eq_true_iff] at on
    have q := on.1
    have a := unitsBit (n-d) i 0 (by decide)
    simp only [Nat.add_zero,decide_true,Bool.and_true] at a
    rw [a] at q
    have := of_decide_eq_true q
    omega
  by_cases take : m.testBit (64*i)=true
  · refine ⟨i+d,opt take,?_⟩
    intro b hb
    change (x ^^^ ((m * (2^64-1)) &&& (x ^^^ (x >>> (64*d))))).testBit (64*i+b)=_
    rw [Nat.testBit_xor,Nat.testBit_and,spreadBits sp (Nat.le_refl 64) _ _ hb,
      take,decide_eq_true hb,Bool.and_true,Bool.true_and,Nat.testBit_xor,
      Nat.testBit_shiftRight,show 64*d+(64*i+b)=64*(i+d)+b by omega]
    simp
  · refine ⟨i,hi,?_⟩
    intro b hb
    change (x ^^^ ((m * (2^64-1)) &&& (x ^^^ (x >>> (64*d))))).testBit (64*i+b)=_
    rw [Nat.testBit_xor,Nat.testBit_and,spreadBits sp (Nat.le_refl 64) _ _ hb,
      Bool.eq_false_iff.mpr take,Bool.false_and,Bool.false_and,Bool.xor_false]

theorem trace (n h y l : Nat) : Sub 64 (collect n h y l) n y n := by
  induction l with
  | zero => exact fun i hi => ⟨i,hi,fun _ _ => rfl⟩
  | succ l ih =>
    intro i hi
    obtain ⟨j,hj,b⟩ := single n (1 <<< l) l h (collect n h y l) i hi
    obtain ⟨k,hk,c⟩ := ih j hj
    exact ⟨k,hk,fun a ha => (b a ha).trans (c a ha)⟩

def good (x m y n h l : Nat) :=
  Nat.ble m n && Nat.beq (Nat.land (collect n h y l) (mask31 (Nat.mul 64 m))) x

theorem matched {x m y n h l : Nat} (ok : good x m y n h l=true) : Sub 64 x m y n := by
  unfold good at ok
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
  intro i hi
  obtain ⟨j,hj,a⟩ := trace n h y l i (Nat.lt_of_lt_of_le hi ok.1)
  refine ⟨j,hj,fun b hb => ?_⟩
  have mask : mask31 (Nat.mul 64 m)=2^(64*m)-1 := by
    change (1 <<< (64*m))-1=_
    rw [Nat.shiftLeft_eq,Nat.one_mul]
  have eq : collect n h y l &&& (2^(64*m)-1)=x := by rw [←mask]; exact ok.2
  rw [←eq,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    decide_eq_true (by omega),Bool.and_true]
  exact a b hb
end Gather64
end T31.Search.Packed.Pilot.Dictionary
end
