module
public import T31.Bit4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 512
set_option maxRecDepth 8192
namespace T31.One.Lane
open Cert
noncomputable section

def flat : ℕ := rep 56 4 * 2^80
def inc4 := flat * 128
def raw4 (x j : ℕ) := at56 (x >>> 80) j
def pad4 (p : TP) (n : ℕ) : TP := {p with cost:=p.cost + rep 360 n * inc4}

theorem flat_bit {j : ℕ} (hj : j<4) : (flat*2^55).testBit (80+56*j+55) = true := by
  interval_cases j <;> decide +kernel

theorem flat_low {x : ℕ} (h : (flat*2^55) &&& x = 0) {j : ℕ} (hj : j<4) :
    raw4 x j < 2^55 := by
  have t := congrArg (fun y : ℕ => y.testBit (80+56*j+55)) h
  simp only [Nat.testBit_and,flat_bit hj,Bool.true_and] at t
  change get 56 (x >>> 80) j < 2^55
  by_contra! p
  have q := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt p (get_lt ..)
  rw [get_bit,Nat.testBit_shiftRight,← add_assoc,t] at q
  simp at q

theorem flat_expand {x : ℕ} (a : x<2^360) (h : (flat*2^55) &&& x = 0) :
    x + inc4 < 2^360 ∧ get 80 (x+inc4) 0 = get 80 x 0 ∧
    (∀ j, j<4 → raw4 (x+inc4) j = raw4 x j + 128) ∧ raw4 (x+inc4) 4 = raw4 x 4 := by
  let y := x >>> 80
  let v := rep 56 4 * 128
  let f := fun j : ℕ => if j < 4 then 128 else 0
  have p : v = pack 56 5 f := by
    rw [show v = pack 56 4 (fun _ => 128) from rep_mul (by decide) _ _]
    unfold pack
    conv_rhs => rw [Finset.sum_range_succ,show f 4 = 0 by rfl,mul_zero,add_zero]
    exact Finset.sum_congr rfl fun j hj => by rw [show f j=128 from if_pos (Finset.mem_range.mp hj)]
  have l : Tight 56 5 y := by
    unfold Tight y
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity)]
    exact a.trans_eq (by decide +kernel)
  have no : Fits 56 5 (fun j => get 56 y j + f j) := by
    intro j hj
    change get 56 y j + f j < 2^56
    by_cases hj : j<4
    · have r : get 56 y j < 2^55 := flat_low h hj
      rw [show f j = 128 from if_pos hj];omega
    rw [show f j = 0 from if_neg hj,add_zero]
    exact get_lt ..
  have g : y+v = pack 56 5 (fun j => get 56 y j + f j) := by
    rw [p]; exact (congrArg (· + pack 56 5 f) (pack_get l).symm).trans (pack_add ..)
  have E : inc4 = 2^80*v := by unfold inc4 flat v;ring
  have Y : (x+inc4) >>> 80 = y+v := by
    rw [E,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by positivity)]
    rw [← Nat.shiftRight_eq_div_pow]
  have z (j : ℕ) (hj : j<5) : raw4 (x+inc4) j = raw4 x j + f j := by
    change get 56 ((x+inc4) >>> 80) j = get 56 y j + f j
    rw [Y,g,get_pack no j hj]
  refine ⟨?_,?_,fun j hj => (z j (by omega)).trans (by rw [show f j = 128 from if_pos hj]),z 4 (by decide)⟩
  · have t := tight_pack no
    rw [← g,← Y] at t
    unfold Tight at t
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity)] at t
    exact t.trans_eq (by decide +kernel)
  rw [get0,get0,E,Nat.add_mul_mod_self_left]

theorem check_pad {p : TP} {w : Wire} {test : TP → Bool} (k : paidCost p w test = true) :
    test (pad4 p w.n) = true ∧ Tight 360 w.n p.cost ∧
      ∀ i, i<w.n → (flat*2^55) &&& get 360 p.cost i = 0 := by
  have u := unbind k
  have v := unbind u
  let c := rep 360 w.n
  have eo : ((1 <<< (360*w.n))-1)/((1 <<< 360)-1) = c := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,pow_mul];rfl
  change (Nat.beq (((((1 <<< (360*w.n))-1)/((1 <<< 360)-1) * rep 56 4) <<< 80 <<< 55) &&& p.cost) 0 &&
    Nat.beq (p.cost >>> (360*w.n)) 0 && test {p with cost:=p.cost+128*((((1 <<< (360*w.n))-1)/((1 <<< 360)-1)*rep 56 4) <<< 80)}) = true at v
  rw [eo,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at v
  have e : 128*((c*rep 56 4) <<< 80) = rep 360 w.n * inc4 := by
    rw [Nat.shiftLeft_eq];unfold c inc4 flat;ring
  rw [e] at v
  obtain ⟨⟨a,b⟩,s⟩ := v
  have y : Tight 360 w.n p.cost := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul] at b
    exact (Nat.div_eq_zero_iff.mp b).resolve_left (by positivity)
  refine ⟨s,y,?_⟩
  have d : ((c*rep 56 4) <<< 80 <<< 55) = rep 360 w.n * (flat*2^55) := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]; unfold c flat; ring
  rw [d,rep_mul (by decide)] at a
  intro i hi
  have g := congrArg (fun x => get 360 x i) a
  change get 360 (_ &&& p.cost) i = get 360 0 i at g
  rw [get_and,get_pack (show Fits 360 w.n (fun _ => flat*2^55) from
    fun _ _ => show flat*2^55<2^360 by decide +kernel) i hi,show get 360 0 i = 0 by rw [get,fetch,Nat.zero_div,Nat.zero_mod]] at g
  exact g
end
end T31.One.Lane
