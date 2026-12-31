module
public import T31.AxisBlock

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

def cap4 (z : ℕ) := 10*bulk+(z+128)*2^46
def head4 (hdr r : ℕ) := get 144 hdr r
def pushed (p : TP) (r i : ℕ) := cap4 (raw4 (costW p r) i)
def allowance (z : ℕ) := get 56 (z >>> 80) 0

structure PaidBits (p : TP) (hdr used x y z w r : ℕ) : Prop where
  active : used.testBit (128*r) = true
  charge : allow p r = allowance (head4 hdr r)
  left : get 128 x r ≤ pushed p r 0
  mid : get 128 y r ≤ pushed p r 1
  right : get 128 z r ≤ pushed p r 2
  total : get 128 w r ≤ charged p r 3 * 2^46

theorem hit_eq {x i z : ℕ} (a : hit4 x i z = true) : get 128 x i ≤ cap4 z := by
  unfold cap4
  rw [← Nat.shiftLeft_eq]
  exact Nat.le_of_ble_eq_true a

theorem valid_paid {p : TP} {cp : CP} {hdr used x y z w r : ℕ}
    (pass : valid4 p cp hdr used x y z w = true) (hr : r<cp.nl)
    (openCell : (head4 hdr r).testBit 72 = false) : PaidBits p hdr used x y z w r := by
  have t := unbind (unbind (forall_ok pass r hr))
  have a := (Bool.and_eq_true_iff.mp t).2
  have b := (Bool.or_eq_true_iff.mp a).resolve_left (Bool.eq_false_iff.mp openCell)
  obtain ⟨onbit,more⟩ := Bool.and_eq_true_iff.mp b
  have u := unbind more
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at u
  refine ⟨onbit,u.1.1.1.1,hit_eq u.1.1.1.2,hit_eq u.1.1.2,hit_eq u.1.2,?_⟩
  rw [← Nat.shiftLeft_eq]
  exact u.2

theorem valid_eq {p : TP} {cp : CP} {hdr used x y z w r : ℕ}
    (pass : valid4 p cp hdr used x y z w = true) (hr : r<cp.nl) :
    atN (costW p r) 73 0 = get 73 (head4 hdr r) 0 := by
  have t := unbind (unbind (forall_ok pass r hr))
  exact Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp t).1

theorem billed {p : TP} {cp : CP} {hdr used x y z w r h : ℕ}
    (pass : valid4 p cp hdr used x y z w = true) (hr : r<cp.nl) (key : keyed p r h) :
    get 72 (head4 hdr r) 0 = h ∧ skip p r = (head4 hdr r).testBit 72 ∧
      ((head4 hdr r).testBit 72 = false → PaidBits p hdr used x y z w r) := by
  have e := valid_eq pass hr
  unfold get at e
  have k := congrArg (fun x => atN x 72 0) e
  have t := congrArg (fun x : ℕ => x.testBit 72) e
  rw [low73,low73] at k
  rw [test73,test73] at t
  exact ⟨k.symm.trans key,t,valid_paid pass hr⟩

end
end T31.One.Lane.Block
