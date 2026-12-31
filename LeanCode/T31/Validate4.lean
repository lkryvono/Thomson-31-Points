module
public import T31.Ticket4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

def proj (e : EP) (i : ℕ) := atN e.vs 880 i
def projR (c : CP) (i : ℕ) := atN c.ss 1544 i

theorem mask12_slot {j : ℕ} (hj : j<12) :
    get 64 (mask12*18374686479671623680) j = 18374686479671623680 := by
  interval_cases j <;> decide +kernel

theorem lane56 {x j : ℕ} (h : good12 x = true) (hj : j<12) : lane x j < 2^56 := by
  have t : x &&& (mask12*18374686479671623680) = 0 := Nat.eq_of_beq_eq_true h
  have z := congrArg (fun y => get 64 y j) t
  rw [get_and,mask12_slot hj] at z
  have y : get 64 0 j = 0 := by simp [get,fetch]
  rw [y,show 18374686479671623680 = (255:ℕ) <<< 56 by decide] at z
  have s := congrArg (· >>> 56) z
  rw [Nat.shiftRight_and_distrib,Nat.shiftLeft_shiftRight,show 255=(2:ℕ)^8-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at s
  change get 64 x j < 2^56
  have := get_lt 64 x j
  omega

theorem proj_good {d : Data} {f i : ℕ} {a : CP} {e : EP} {mesh : Row}
    (h : checkProj d f a e mesh i = true) : good12 (atN (proj e i) 768 0) = true := by
  unfold checkProj at h
  rw [show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x))] at h
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1

theorem proj_small {d : Data} {f i : ℕ} {a : CP} {e : EP} {mesh : Row}
    (h : checkProj d f a e mesh i = true) : Small6 (proj e i) := by
  intro j hj
  have l := lane56 (proj_good h) (by omega : j<12)
  have t := get_sub 64 (proj e i) 12 0 j (by omega)
  rw [mul_zero,zero_add] at t
  change get 64 (atN (proj e i) 768 0) j = get 64 (proj e i) j at t
  change get 64 (proj e i) j < 2^56
  rw [← t]
  exact l

end
end T31.One.Lane.Block
