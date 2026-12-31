module
public import T31.BankGate
public import T31.TriadProof
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace Cert.Triad5
open Cert Fast4 Pool5
noncomputable section
theorem armOk {a b : Arm} (h : eqArm a b = true) : a=b := by
  cases a; cases b
  simp only [eqArm,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
  rfl
theorem frameOk {a b : Frame} (h : eqFrame a b = true) : a=b := by
  cases a; cases b
  simp only [eqFrame,Bool.and_eq_true,Nat.beq_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨x,y⟩,z⟩,rfl⟩,rfl⟩ := h
  rw [armOk x,armOk y,armOk z]
theorem twinOk {a b : Frame} {r k kn : Nat} {m : Row}
    (h : twin a b r = true) (ok : check k kn m a = true) : check k kn m b = true := by
  unfold twin at h
  cases E : Nat.beq r 0 <;> simp only [E,Bool.cond_false,Bool.cond_true] at h
  case true =>
    rw [← frameOk h];exact ok
  obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp h
  cases J : Nat.beq r 1 <;> simp only [J,Bool.cond_false,Bool.cond_true] at u
  case true =>
    rw [← frameOk u] at l ⊢
    exact (check_cycle l).mpr ok
  rw [← frameOk u] at l ⊢
  have E : stride (cycle (cycle a)) (cycle (cycle (cycle a))) = true := by
    simp only [stride,cycle,Bool.and_eq_true,Nat.beq_eq] at l ⊢
    exact ⟨⟨l.1.1,l.1.2.symm⟩,l.2.symm⟩
  exact (check_cycle E).mp ok
end
end Cert.Triad5
namespace T31.One.Lane.Fix
open Cert Cert.Triad5 Pool5
noncomputable section
def slab5 (v i j : ℕ) := atN (atN v 18752 i) 64 j
theorem bitSlab5 (v i j : ℕ) (h : j < 293) : column v i j = slab5 v i j := by
  change get 64 v (293*i+j) = get 64 (get 18752 v i) j
  apply Nat.eq_of_testBit_eq
  intro k
  rw [get_bit,get_bit,get_bit]
  by_cases hk : k < 64
  · have K : 64*j+k<18752 := by omega
    rw [show 64*(293*i+j)+k = 18752*i+(64*j+k) by ring]
    simp [K]
  simp [hk]
theorem sameSlab5 (v i : ℕ) (d : Data) (k : d.k ≤ 23) (a : SideBox) :
    sameAxis d a (column v i) (slab5 v i) = true := by
  have F (l n : ℕ) (b : l+n≤293) : sameAt (column v i) (slab5 v i) l n = true := by
    apply all_ok
    intro j h
    exact Nat.beq_eq.mpr (bitSlab5 v i (l+j) (by omega))
  apply Cert.join (F 0 41 (by decide))
  apply all_ok
  intro j hj
  rw [bind_eq,Bool.or_eq_true]
  change j < d.k-1-1 at hj
  exact Or.inr (F (41+12*j) 12 (by omega))
theorem slabCell {k kn : ℕ} {a b c : SideBox} {D : I} {v : ℕ} (H : k ≤ 23)
    (e : Fast4.cellValid (Pool5.bare k kn) a b c D (slab5 v 0) (slab5 v 1) (slab5 v 2) = true) :
    Fast4.cellValid (Pool5.bare k kn) a b c D (column v 0) (column v 1) (column v 2) = true := by
  simp only [Fast4.cellValid,Bool.and_eq_true,fast_good] at e ⊢
  exact ⟨⟨⟨e.1.1.1,sameAxis.row (sameSlab5 v 0 (Pool5.bare k kn) H a) e.1.1.2⟩,
    sameAxis.row (sameSlab5 v 1 (Pool5.bare k kn) H b) e.1.2⟩,sameAxis.row (sameSlab5 v 2 (Pool5.bare k kn) H c) e.2⟩
end
end T31.One.Lane.Fix
