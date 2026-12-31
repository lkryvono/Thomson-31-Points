module
meta import T31Reader
public import T31.StarArchive
public import T31.StarLink

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

variable {w i j x y z b : Nat} {a : Job}
theorem off (h : FitsWord w x) (q : w≤i) : lane x i=0 :=
  bitZero.mpr (fun _ _ => noHigh h (by omega))
theorem lowOfOff (h : ∀ i, w≤i → lane x i=0) : FitsWord w x := by
  apply fitsOf
  intro b hb
  have v := bitZero.mp (h (b/32) (by omega)) (b%32) (by omega)
  rwa [bit,show 32*(b/32)+b%32=b by omega] at v

theorem fitAdd (hx : FitsWord w x) (hy : FitsWord w y)
    (good : ∀ i, i<w → lane x i+lane y i<4294967296) : FitsWord w (x+y) := by
  apply lowOfOff
  intro i hi
  rw [laneAdd,off hx hi,off hy hi]
  · intro j _
    by_cases q : j<w
    · exact good _ q
    · rw [off hx (by omega),off hy (by omega)]
      decide

theorem fitMul (hx : FitsWord w x)
    (good : ∀ i, i<w → lane x i*y<4294967296) : FitsWord w (x*y) := by
  apply lowOfOff
  intro i hi
  rw [laneTimes,off hx hi,Nat.zero_mul]
  intro j _
  by_cases q : j<w
  · exact good _ q
  · rw [off hx (by omega),Nat.zero_mul]
    decide

theorem repLow (w : Nat) (h : x<2147483648) : Small w (ones31 w*x) :=
  fun _ hi => by rw [laneRepeat hi (by omega)]; exact h
theorem fitOne (w : Nat) : FitsWord w (ones31 w) := by
  simpa only [Nat.mul_one] using repeatSmall w (by decide : 1<4294967296)

theorem shiftRead (x : Nat) (le : j≤i) :
    lane (x <<< (32*j)) i = lane x (i-j) := by
  apply laneExt (laneLt _ _) (laneLt _ _)
  intro k hk
  rw [laneBit _ _ hk,laneBit _ _ hk,bit,bit,Nat.testBit_shiftLeft,decide_eq_true (by omega),
    Bool.true_and,show 32*i+k-32*j=32*(i-j)+k by omega]

theorem shiftLost (x : Nat) (gt : i<j) : lane (x <<< (32*j)) i=0 := by
  apply bitZero.mpr
  intro k hk
  rw [bit,Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and]

theorem smallBitBound (h : ∀ k, b≤k → k<32 → bit x i k=false) : lane x i<2^b := by
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨k,hk,p⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow bad
  by_cases q : k<32
  · rw [laneBit _ _ q,h _ hk q] at p
    contradiction
  · have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneLt x i)
      (Nat.pow_le_pow_right (n:=2) (i:=32) (j:=k) (by decide) (by omega)))
    exact Bool.false_ne_true (this.symm.trans p)

theorem fitNZ (w x : Nat) : FitsWord w (nz w x) := by
  have eq : nz w x = sp w (x+Words.guard w-ones31 w) 31 := by
    unfold nz sp spray Words.guard
    rw [Nat.and_comm,Words.pickGeneral,Nat.and_comm]
  rw [eq]
  exact fitSpray _ _ _

structure Sound (a : Job) : Prop extends Checked a where
  strip : Strip a.s
  prof : Profile a.t
  clean : Clean a.s
  fitTodo : FitsWord a.w a.todo
  fitFee : FitsWord a.w a.fee

namespace Sound
variable (c : Sound a)
include c
theorem priceBound (hi : i<a.w) : lane a.fee i ≤ 10000001 := by
  have p := testOver hi (by decide : 0<32) c.fitFee c.fee
    (repLow a.w (by decide : 10000001<2147483648))
  have e : over a.w a.fee (ones31 a.w*10000001)=0 := c.price
  rw [e,bit,Nat.zero_testBit,laneRepeat hi (by decide)] at p
  exact Nat.le_of_not_gt fun lt => Bool.false_ne_true (p.trans (decide_eq_true lt))

omit c in
theorem fitHead (a : Job) : FitsWord a.w a.head :=
  fitXor (repeatSmall a.w (by decide : 4294967295<4294967296)) (fitNZ _ _)
theorem priceLane (i : Nat) : lane a.s.lane i<4 :=
  smallBitBound (b:=2) (fun j hj lt => c.strip.2 j hj lt i)
end Sound

end
end T31.Search.Packed.Star
