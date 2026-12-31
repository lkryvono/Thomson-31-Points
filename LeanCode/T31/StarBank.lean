module
meta import T31Reader
public import T31.StarLimb

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

def credit (x : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => credit x i+lane x i

theorem credit_mono (x : Nat) {i j : Nat} (h : i≤j) : credit x i≤credit x j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases q : i=j+1
    · rw [q];exact Nat.le_refl _
    rw [credit]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

def carry (a : Job) (r : Nat) := (a.bank r <<< (32*2^r)) &&& a.across r
variable {a : Job} {r i k j : Nat}
theorem hitRange (C : Checked a) (start : Live a.heads k) (ki : k≤i)
    (hi : i<a.w) (hj : j<32) (on : bit (a.across r) i j=true) :
    k+2^r≤i := by
  induction r generalizing i with
  | zero =>
    rw [Job.across,flipBit hi hj,C.starts] at on
    by_cases h : k=i
    · subst i
      exact False.elim (Bool.false_ne_true (on.symm.trans (start _ hj)))
    omega
  | succ r ih =>
    rw [Job.across,andBit] at on
    have le := ih ki hi on.1
    have p := on.2
    rw [←laneBit _ _ hj,shiftRead _ (by omega),laneBit _ _ hj] at p
    have ge := ih (i:=i-2^r) (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi) p
    rw [Nat.pow_succ]
    omega

theorem fitAcross (a : Job) (r : Nat) : FitsWord a.w (a.across r) := by
  induction r with
  | zero => exact fitXor (repeatSmall a.w (by decide : 4294967295<4294967296)) (Sound.fitHead a)
  | succ r ih => exact fitAnd ih _

theorem carryBound (a : Job) (r i : Nat) :
    lane (carry a r) i≤lane (a.bank r) (i-2^r) := by
  rw [carry,laneAnd]
  apply Nat.le_trans Nat.and_le_left
  by_cases q : 2^r≤i
  · rw [shiftRead _ q];exact Nat.le_refl _
  rw [shiftLost _ (by omega)]
  exact Nat.zero_le _

namespace Sound
variable (C : Sound a)
include C
theorem limit (hr : r≤5) (hi : i<a.w) :
    lane (a.bank r) i ≤ 10000001*2^r := by
  induction r generalizing i with
  | zero => exact C.priceBound hi
  | succ r ih =>
    have h : 2^r≤16 := Nat.pow_le_pow_right (n:=2) (i:=r) (j:=4) (by decide) (by omega)
    have lu (j : Nat) (hj : j<a.w) :
        lane (a.bank r) j + lane (carry a r) j ≤ 2*(10000001*2^r) := by
      have p := ih (by omega) hj
      have q := Nat.le_trans (carryBound a r j) (ih (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj))
      omega
    change lane (a.bank r + carry a r) i ≤ _
    rw [laneAdd (fun j hj => by have := lu j (by omega);omega),Nat.pow_succ]
    have := lu _ hi
    omega

theorem addSafe (hr : r<5) (hi : i<a.w) :
    lane (a.bank r) i + lane (carry a r) i < 4294967296 := by
  have h : 2^r≤16 := Nat.pow_le_pow_right (n:=2) (i:=r) (j:=4) (by decide) (by omega)
  have := C.limit (r:=r) (by omega) hi
  have := Nat.le_trans (carryBound a r i) (C.limit (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi))
  omega

theorem bankFits (hr : r≤5) : FitsWord a.w (a.bank r) := by
  induction r with
  | zero => exact C.fitFee
  | succ r ih =>
    exact fitAdd (ih (by omega)) (fitRight _ (fitAcross a r)) (fun _ hj => C.addSafe hr hj)

theorem bucket (start : Live a.heads k) (ki : k≤i) (hi : i<a.w) (hr : r≤5) :
    credit a.fee (max k (i+1-2^r)) + lane (a.bank r) i ≤ credit a.fee (i+1) := by
  induction r generalizing i with
  | zero =>
    rw [show max k (i+1-2^0)=i by omega,credit]
    exact Nat.le_refl _
  | succ r ih =>
    have l := ih ki hi (by omega)
    have sum : lane (a.bank (r+1)) i = lane (a.bank r) i + lane (carry a r) i :=
      laneAdd (fun j hj => C.addSafe hr (by omega))
    rw [sum,Nat.pow_succ]
    by_cases q : k+2^r ≤ i
    · have h := ih (i:=i-2^r) (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi) (by omega)
      have := carryBound a r i
      rw [show max k (i+1-2^r)=i-2^r+1 by omega] at l
      rw [show i-2^r+1-2^r=i+1-2^r*2 by omega] at h
      omega
    · have z : lane (a.across r) i=0 := bitZero.mpr (fun j hj => Bool.eq_false_iff.mpr
        (fun hit => q (hitRange C.toChecked start ki hi hj hit)))
      rw [carry,laneAnd,z,Nat.and_zero]
      have m := credit_mono a.fee (show max k (i+1-2^r*2) ≤ max k (i+1-2^r) by omega)
      omega

theorem atEnd (start : Live a.heads k) (ki : k≤i) (hi : i<a.w) (last : lane a.rest i=0) :
    credit a.fee k + 10000000 < credit a.fee (i+1) := by
  have p := C.bucket start ki hi (by decide : 5≤5)
  have m := credit_mono a.fee (show k≤max k (i+1-2^5) by omega)
  have sm : Small a.w (a.bank 5) := by
    intro j hj
    have h := C.limit (r:=5) (by decide) hj
    omega
  have rest : Small a.w a.rest := lowXor C.todo (lowAnd C.todo _)
  have goal : bit a.enough i 0 = false := by rw [C.paid,bit,Nat.zero_testBit]
  rw [Bool.eq_false_iff,Ne,Job.enough,flipBit hi (by decide),Bool.not_eq_false,orBit,
      testNZ hi (by decide) rest,Job.o,testOver hi (by decide) (C.bankFits (by decide)) sm
        (repLow _ (by decide : 10000000<2147483648)),
      laneRepeat hi (by decide),decide_eq_true_eq,decide_eq_true_eq] at goal
  omega
end Sound
end
end T31.Search.Packed.Star
