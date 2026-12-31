module
meta import T31Reader
public import T31.Capacity
public import T31.Open

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed

variable {d : Edit} {i j a b l r h : Nat} {t : Tables31} {v : View} {T : Target}
theorem smallUsed (small : revs d.w d.s 31 = 0) : Small d.w d.U :=
  lowAgg (by decide : 31≤32) (fun k hk =>
    lowOr (rowsLow small k hk) (revsLow _ _ k (by omega)))

theorem smallNbr (small : revs d.w d.s 31 = 0) (x : Nat) : Small d.w (d.nbr x) :=
  lowOr (lowSel (by decide : 31≤32) (rowsLow small) x)
    (lowSel (by decide : 32≤32) (revsLow d.w d.s) x)

namespace Valid
variable (z : Valid d i t v T)
include z

theorem useMask : lane d.U i = 2^v.n-1 := by
  have sm := smallUsed (d:=d) z.small
  have bound : 2^v.n ≤ 2^31 := Nat.pow_le_pow_right (by decide) z.real.size
  apply laneExt (laneLt _ _) (by omega)
  intro k hk
  rw [laneBit _ _ hk,Nat.testBit_two_pow_sub_one]
  by_cases q : k<31
  · exact Bool.eq_iff_iff.mpr ((atUsed z.valid z.hi q).trans (Iff.of_eq decide_eq_true_eq.symm))
  · have eq : k=31 := by omega
    rw [eq,smallBit sm z.hi,decide_eq_false (Nat.not_lt_of_ge z.real.size)]

theorem nextAt (hj : j<31) : bit d.next i j = true ↔ j=v.n := by
  have sm := smallUsed (d:=d) z.small
  have sj : j<32 := by omega
  have ok : ∀ k, k ≤ i → lane d.U k + lane (ones31 d.w) k < 4294967296 := by
    intro k hk
    have le := Nat.lt_of_le_of_lt hk z.hi
    rw [laneOne le]
    have := sm k le
    omega
  have add : lane (d.U + ones31 d.w) i = 2^v.n := by
    rw [laneAdd ok,z.useMask,laneOne z.hi,Nat.sub_add_cancel (Nat.two_pow_pos _)]
  rw [Edit.next,andBit,←laneBit _ _ sj,add,Nat.testBit_two_pow]
  have low : bit (Words.low d.w) i j = true := (Words.low_bit z.hi sj).trans (decide_eq_true hj)
  simp [low,eq_comm]

theorem closeAt (f : Frame d i t v a b l r h) (hj : j<v.n) (q : closable v h j) :
    bit (d.close t) i j = true := by
  have j31 := Nat.lt_of_lt_of_le hj z.real.size
  have j32 : j<32 := by omega
  rw [Edit.close,orBit,orBit,f.elsewhere j31,z.atFull hj,aggBit (by decide)]
  rcases q with other|full|⟨missing,lo,hi,free⟩
  · exact .inl (.inl other)
  · exact .inl (.inr (Nat.le_of_eq full.symm))
  have small : v.drawn j ≤ 7 := by
    have := Nat.le_trans (z.real.bounded hj).1 (z.real.bounded hj).2
    rcases z.valid.residual _ hj missing with ⟨_,q⟩|⟨_,q⟩ <;> omega
  let k := v.drawn j - 4
  have eq : k+4=v.drawn j := by unfold k; omega
  refine .inr ⟨k,by omega,?_⟩
  rw [andBit,andBit,andBit,eq,z.unknown hj,atFree z.valid z.hi z.occ z.real.size z.prof lo small j32,
    Edit.D,thresholdExact z.real z.valid z.hi hj (by omega) (by omega),flipBit z.hi j32]
  refine ⟨⟨⟨free,missing⟩,Nat.le_refl _⟩,?_⟩
  split
  · rw [Bool.eq_false_iff,Ne,thresholdExact z.real z.valid z.hi hj (by omega) (by omega)]
    omega
  · exact Nat.zero_testBit _

end Valid
end T31.Search.Packed
