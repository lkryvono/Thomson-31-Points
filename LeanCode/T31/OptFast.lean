module
meta import T31Reader
public import T31.OptBlend
public import T31.OptMarks

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

variable {i j w b k x y h : Nat}

def fast (w x : Nat) :=
  Nat.land (Nat.shiftRight (Nat.mul (bytes w x) 16843009) 24) (Nat.mul (ones31 w) 63)

theorem fastLane (hi : i<w) (x : Nat) : lane (fast w x) i=lane (count w x) i := by
  let z := bytes w x*16843009
  have eq : chunk 8 z (4*i+3)=lane (count w x) i :=
    (totalByte hi x).trans (countSpec w x i (by omega)).symm
  have lt : lane (count w x) i<2^6 := Nat.lt_of_le_of_lt (countMax hi x) (by decide)
  change lane ((z >>> 24) &&& (ones31 w*63)) i=_
  rw [laneAnd,laneRepeat hi (by decide)]
  apply laneExt (Nat.lt_of_le_of_lt Nat.and_le_left (laneLt _ _)) (laneLt _ _)
  intro j hj
  rw [Nat.testBit_and,show 63=2^6-1 by rfl,Nat.testBit_two_pow_sub_one]
  by_cases q : j<6
  · rw [decide_eq_true q,Bool.and_true,laneBit _ _ hj,bit,Nat.testBit_shiftRight,
      ←eq,cBit (by omega),show 24+(32*i+j)=8*(4*i+3)+j by omega]
  · rw [decide_eq_false q,Bool.and_false,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega : 6≤j)))]

theorem fastEq (w x : Nat) : fast w x=count w x := by
  have hf : FitsWord w (fast w x) := fitRight _ (repeatSmall _ (by decide : 63<4294967296))
  have hc : FitsWord w (count w x) := countFits _ _
  apply Nat.le_antisymm (wordOrder hf (fun _ q => Nat.le_of_eq (fastLane q x)))
    (wordOrder hc (fun _ q => Nat.le_of_eq (fastLane q x).symm))

end
end T31.Search.Packed.Wild
