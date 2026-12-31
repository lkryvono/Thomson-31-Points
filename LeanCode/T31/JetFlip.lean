module
public import T31.JetTabOK

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

set_option maxRecDepth 8192
open Set
structure Inverts (a b : Model) (s : ℝ) : Prop where
  w : b.w = a.w
  C : b.C = a.C
  Add : b.a.dd s = a.b.dd s
  Bdd : b.b.dd s = a.a.dd s
  Zdd : b.z.dd s = -a.z.dd s
  Z : b.z.v s = -a.z.v s
  D : b.z.d s = -a.z.d s
  A : b.a.v s = a.b.v s
  B : b.b.v s = a.a.v s

theorem flip_body (B B' w m A a v z : Jet) (s : ℝ) :
    Inverts (body false B w m A a v z) (body true B' w m A a v z) s := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [body,flipJ,Bool.cond_false,Bool.cond_true,Jet.mul,Jet.add,Jet.scale] <;> ring

theorem flip_model (d : Data) (k e : ℕ) (s : ℝ) :
    Inverts (model d (2*e) k) (model d (2*e+1) k) s := by
  simp only [model,bit_mod,show 2*e/2=e by omega,show (2*e+1)/2=e by omega,
    decide_eq_false (show ¬ 2*e%2 ≠ 0 by omega),decide_eq_true (show (2*e+1)%2 ≠ 0 by omega)]
  cases linked d e
  · simp only [Bool.cond_false]
    constructor <;> simp [bare,Jet.constant]
  exact flip_body .. 

theorem two_lanes {p q : ℕ} (a : atN p 128 0 = atN q 128 0) {i : ℕ} (hi : i<2) :
    lane p i = lane q i := by
  change get 64 p i = get 64 q i
  apply Nat.eq_of_testBit_eq
  intro j
  rw [get_bit,get_bit]
  by_cases u : j<64
  · have t := congrArg (fun z => Nat.testBit z (64*i+j)) a
    change (get 128 p 0).testBit _ = (get 128 q 0).testBit _ at t
    rw [get_bit,get_bit,mul_zero,zero_add,decide_eq_true (show 64*i+j<128 by omega),Bool.true_and,Bool.true_and] at t
    rw [t]
  simp [u]

end
end T31.One.Lane.Fix
