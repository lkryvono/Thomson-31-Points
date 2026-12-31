module
meta import T31Reader
public import T31.RunProof
public import T31.Forest

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace T31.Search.Packed
noncomputable section

def idx : Col → Nat
  | .q0 => 0
  | .q1 => 1
  | .q2 => 2
  | .q3 => 3
  | .q4 => 4
  | .q5 => 5
  | .q6 => 6
  | .q7 => 7
  | .q8 => 8
  | .q9 => 9
  | .q10 => 10
  | .q11 => 11
  | .q12 => 12
  | .q13 => 13
  | .q14 => 14
  | .q15 => 15
  | .q16 => 16
  | .q17 => 17
  | .q18 => 18
  | .q19 => 19
  | .q20 => 20
  | .q21 => 21
  | .q22 => 22
  | .q23 => 23
  | .q24 => 24
  | .q25 => 25
  | .q26 => 26
  | .q27 => 27
  | .q28 => 28
  | .q29 => 29
  | .q30 => 30
  | .h0 => 31
  | .h1 => 32
  | .h2 => 33
  | .h3 => 34
  | .l4 => 35
  | .l5 => 36
  | .l6 => 37
  | .l7 => 38
  | .cap6 => 39
  | .lane => 40

def rawRow (x : Nat) : Row := fun c j =>
  match c with
  | .lane => false
  | _ => x.testBit (32*idx c+j.val)

def fanRow (n x i : Nat) : Row := fun c j =>
  match c with
  | .l4 => x.testBit (1280+(32*n*0+(32*i+j.val)))
  | .l5 => x.testBit (1280+(32*n*1+(32*i+j.val)))
  | .l6 => x.testBit (1280+(32*n*2+(32*i+j.val)))
  | .l7 => x.testBit (1280+(32*n*3+(32*i+j.val)))
  | _ => rawRow x c j

def ReadyHeader (x : Nat) := ∀ k, k<4 → x.testBit (32*(31+k)+31)=false

variable {i n x j : Nat}
theorem baseChunk (z : Nat) : z &&& 4294967295 < 2^32 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
theorem baseBound (x : Nat) (c : Col) : col (root31 x) c < 2^32 := by
  cases c <;> first | exact baseChunk _ | exact (by decide : 0 < 2^32)
theorem baseBit (x u : Nat) (hj : j<32) :
    bit ((x >>> u) &&& 4294967295) 0 j=x.testBit (u+j) := by
  change (((x >>> u) &&& (2^32-1))).testBit (0+j) = _
  rw [Nat.zero_add,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    decide_eq_true hj,Bool.and_true]

theorem singleRow (x : Nat) : payload (root31 x) 0 = rawRow x := by
  funext c j
  cases c <;> first | rfl | exact baseBit x _ j.isLt

def activeFan (n : Nat) := 4294967295 * ones31 n
theorem activeFanBits (hi : i<n) (hj : j<32) : bit (activeFan n) i j=true := by
  rw [activeFan,Nat.mul_comm,repeatBit hi hj (by decide)]
  change (2^32-1 : Nat).testBit j=true
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]
theorem columnSupport (hm : x<2^32) : Supported (activeFan n) (ones31 n*x) := by
  intro b low
  by_cases q : 32*n≤b
  · exact noHigh (repeatSmall n hm) q
  · have m := activeFanBits (i:=b/32) (j:=b%32) (n:=n) (by omega) (by omega)
    rw [bit,show 32*(b/32)+b%32=b by omega,low] at m
    contradiction
theorem andSupport (x y : Nat) : Supported x (x &&& y) :=
  fun i h => by rw [Nat.testBit_and,h,Bool.false_and]

theorem fanClean (n x : Nat) : Clean (fan31 n x) := by
  intro c
  change Supported (activeFan n) _
  cases c <;> first | exact andSupport _ _ | exact columnSupport (baseChunk _) |
    exact fun _ _ => Nat.zero_testBit _

theorem repeated (hi : i<n) (x u : Nat) (hj : j<32) :
    bit (ones31 n*((x >>> u) &&& 4294967295)) i j = x.testBit (u+j) := by
  rw [repeatBit hi hj (baseChunk _)]
  have h := baseBit x u hj
  rw [bit,Nat.mul_zero,Nat.zero_add] at h
  exact h

theorem labelChunk (hi : i<n) (x u : Nat) (hj : j<32) :
    bit (activeFan n &&& ((x >>> 1280) >>> ((n <<< 5)*u))) i j =
      x.testBit (1280+(32*n*u+(32*i+j))) := by
  unfold bit
  rw [Nat.testBit_and,show (activeFan n).testBit (32*i+j)=true from activeFanBits hi hj,
    Bool.true_and,Nat.testBit_shiftRight,Nat.testBit_shiftRight,comboWidth]

theorem fanPayload (hi : i<n) (x : Nat) : payload (fan31 n x) i = fanRow n x i := by
  funext c j
  cases c <;> first | rfl | exact repeated hi x _ j.isLt | exact labelChunk hi x _ j.isLt

theorem baseTidy (ok : ReadyHeader x) : Tidy (root31 x) := by
  intro k hk i
  by_cases q : i=0
  · subst i
    have e : idx (holeCol k)=31+k := by
      have q : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
      rcases q with rfl|rfl|rfl|rfl <;> rfl
    have z := ok k hk
    rw [←e] at z
    have q : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases q with rfl|rfl|rfl|rfl <;> exact (baseBit x _ (by decide : 31<32)).trans z
  exact noHigh (w:=1) (baseBound x (holeCol k)) (by omega)

theorem fanTidy (n : Nat) (ok : ReadyHeader x) : Tidy (fan31 n x) := by
  intro k hk i
  have eq : holes (fan31 n x) k = ones31 n * holes (root31 x) k := by
    have q : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases q with rfl|rfl|rfl|rfl <;> rfl
  rw [eq]
  have bd : holes (root31 x) k < 2^32 := baseBound _ _
  by_cases hi : i<n
  · rw [repeatBit hi (by decide) bd]
    exact baseTidy ok _ hk 0
  exact noHigh (repeatSmall n bd) (by omega)

end
end T31.Search.Packed
