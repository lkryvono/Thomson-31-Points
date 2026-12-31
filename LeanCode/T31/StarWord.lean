module
meta import T31Reader
public import T31.StarDigit

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

variable {a : Job} {k i j : Nat}

theorem wordInit (x m : Nat) : (((x+0 ^^^ 0) &&& m) ^^^ 0) = mux m (0*6+x) 0 := by simp [mux]

theorem Job.wordStep (a : Job) (k : Nat) :
    a.word (k+1)=mux (a.go k) (a.word k*6+a.letter k) (a.word k) := by
  cases k with
  | zero => exact wordInit (a.letter 0) (a.go 0)
  | succ k => rfl

theorem Job.seenStep (a : Job) (k : Nat) :
    a.seen (k+1)=a.seen k ||| (a.go k &&& a.curr k) := by
  cases k with
  | zero => simp [Job.seen]
  | succ k => rfl

namespace Checked
variable (C : Checked a)
include C
theorem goAt (hi : i<a.w) (hj : j<32) (hk : k≤8) :
    bit (a.go k) i j=decide (k<lane a.h i) := by
  have sm : Small a.w a.h := by rw [C.height];exact countSmall _ _
  have fit : FitsWord a.w a.h := digitFits a a.v (by decide : 4≤4)
  rw [Job.go,Job.o,testOver hi hj fit sm
    (repLow a.w (by omega : k<2147483648)),laneRepeat hi (by omega)]

theorem wordSafe (hi : i<a.w) (hk : k≤8) :
    5*lane (a.word k) i+7 ≤ 7*6^k := by
  induction k generalizing i with
  | zero => simp [Job.word]
  | succ k ih =>
    have lu (j : Nat) (hj : j<a.w) : lane (a.word k) j*6 + lane (a.letter k) j < 4294967296 := by
      have pow : 6^k ≤ 6^7 := Nat.pow_le_pow_right (by decide) (by omega)
      have := ih hj (by omega)
      have := letterLow a hj k
      omega
    have mul (j : Nat) (hj : j<a.w) :
        lane (a.word k*6) j = lane (a.word k) j * 6 :=
      laneTimes (fun l hl => by have := lu l (by omega);omega)
    have add : lane (a.word k*6+a.letter k) i=lane (a.word k) i*6+lane (a.letter k) i := by
      rw [laneAdd,mul _ hi]
      intro l hl
      rw [mul _ (by omega)]
      exact lu l (by omega)
    rw [Job.wordStep]
    have eq : lane (mux (a.go k) (a.word k*6+a.letter k) (a.word k)) i =
        if k<lane a.h i then lane (a.word k*6+a.letter k) i else lane (a.word k) i := by
      apply laneExt (laneLt _ _) (by split <;> apply laneLt)
      intro l hl
      rw [laneBit _ _ hl,muxBit,C.goAt hi hl (by omega)]
      by_cases q : k<lane a.h i <;> simp only [q,decide_true,decide_false,Bool.false_eq_true,
        if_true,if_false,laneBit _ _ hl]
    rw [eq,add,Nat.pow_succ]
    have := letterLow a hi k
    have := ih hi (by omega)
    split <;> omega

theorem wordCalc (hi : i<a.w) (hk : k<8) :
    lane (a.word (k+1)) i = if k<lane a.h i then
        lane (a.word k) i*6+lane (a.letter k) i else lane (a.word k) i := by
  have lu (j : Nat) (hj : j<a.w) : lane (a.word k) j*6 + lane (a.letter k) j < 4294967296 := by
    have pow : 6^k ≤ 6^7 := Nat.pow_le_pow_right (by decide) (by omega)
    have := C.wordSafe hj (by omega : k≤8)
    have := letterLow a hj k
    omega
  have mul (j : Nat) (hj : j<a.w) :
      lane (a.word k*6) j = lane (a.word k) j*6 :=
    laneTimes (fun l hl => by have := lu l (by omega); omega)
  have add : lane (a.word k*6+a.letter k) i=lane (a.word k) i*6+lane (a.letter k) i := by
    rw [laneAdd,mul _ hi]
    intro l hl
    rw [mul _ (by omega)]
    exact lu l (by omega)
  rw [Job.wordStep,←add]
  apply laneExt (laneLt _ _) (by split <;> apply laneLt)
  intro j hj
  rw [laneBit _ _ hj,muxBit,C.goAt hi hj (by omega)]
  by_cases q : k<lane a.h i <;> simp only [q,decide_true,decide_false,Bool.false_eq_true,
    if_true,if_false,laneBit _ _ hj]

theorem wordFits (hk : k≤8) : FitsWord a.w (a.word k) := by
  induction k with
  | zero => exact fitZero _
  | succ k ih =>
    have old := ih (by omega)
    have lu (j : Nat) (hj : j<a.w) : lane (a.word k) j*6 + lane (a.letter k) j < 4294967296 := by
      have pow : 6^k ≤ 6^7 := Nat.pow_le_pow_right (by decide) (by omega)
      have := C.wordSafe hj (by omega : k≤8)
      have := letterLow a hj k
      omega
    have prod : FitsWord a.w (a.word k*6) :=
      fitMul old (fun i hi => by have := lu i hi;omega)
    have plus : FitsWord a.w (a.word k*6+a.letter k) :=
      fitAdd prod (digitFits _ _ (by decide : 1≤4)) (by
        intro j hj
        rw [laneTimes (fun l hl => by have := lu l (by omega);omega)]
        exact lu _ hj)
    rw [Job.wordStep]
    exact fitXor old (fitAnd (fitXor plus old) _)
end Checked
end
end T31.Search.Packed.Star
