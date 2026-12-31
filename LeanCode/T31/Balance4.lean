module
public import T31.Coeff4
public import T31.Poly

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
def raw104 (g : ℕ) := g >>> 752
def biased104 (g : ℕ) := raw104 g + laneBias
def dig104 (g : ℕ) := get 104 (biased104 g)
def pos104 (g i : ℕ) := dig104 g i-L
def neg104 (g i : ℕ) := L-dig104 g i
structure Balanced (g : ℕ) : Prop where
  top : biasOK (biased104 g) = true
  small : ∀ i, i<24 → fieldP (biased104 g) i ≤ L+rB ∧ L ≤ fieldP (biased104 g) i + rB

theorem Balanced.width {g : ℕ} (a : Balanced g) (i : ℕ) (u : i<24) :
    pos104 g i ≤ 2^48 ∧ neg104 g i ≤ 2^48 := by
  have t := a.small (23-i) (by omega)
  change get 104 (biased104 g) (23-(23-i)) ≤ L+rB ∧ L ≤ get 104 (biased104 g) (23-(23-i)) +rB at t
  rw [show 23-(23-i)=i by omega] at t
  change dig104 g i ≤ L+2^48 ∧ L ≤ dig104 g i + 2^48 at t
  unfold pos104 neg104
  omega

theorem Balanced.split {g : ℕ} (a : Balanced g) :
    raw104 g + pack 104 24 (neg104 g) = pack 104 24 (pos104 g) + 2^2496 := by
  have b : laneBias = pack 104 24 (fun _ => L) := by
    rw [← rep_mul (by decide : 0<104)]
    decide +kernel
  have top := Nat.eq_of_beq_eq_true a.top
  change biased104 g >>> 2496 = 1 at top
  rw [Nat.shiftRight_eq_div_pow] at top
  have p := Nat.mod_add_div (biased104 g) (2^2496)
  rw [top,mul_one] at p
  have e : pack 104 24 (dig104 g) + 2^2496 = raw104 g + laneBias := by
    unfold dig104
    rw [sum_unroll,show (2^104)^24=(2^2496:ℕ) by decide +kernel]
    exact p
  have t : pack 104 24 (dig104 g) + pack 104 24 (neg104 g) =
      laneBias + pack 104 24 (pos104 g) := by
    rw [b,pack_add,pack_add]
    apply pack_eq
    intro i _
    unfold neg104 pos104
    omega
  omega

def product104 (d : Data) (dr g : ℕ) :=
  atN (coeff d dr * raw104 g + 2^2391 + 2^2495) 104 23
theorem Balanced.mul {g : ℕ} (a : Balanced g) (d : Data) (dr : ℕ) :
    product104 d dr g + (∑ i : T24, scalarM d dr i * neg104 g (23-i.val)) =
    L + ∑ i : T24, scalarM d dr i * pos104 g (23-i.val) := by
  have p := coef_dot d dr (pos104 g) (fun i hi => (a.width i hi).1)
  have n := coef_dot d dr (neg104 g) (fun i hi => (a.width i hi).2)
  apply recover_word p n (coeff d dr)
  rw [← mul_add,a.split,mul_add,mul_comm (coeff d dr) (2^2496)]

end
end T31.One.Lane
