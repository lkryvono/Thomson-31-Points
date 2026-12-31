module
meta import T31Reader
public import T31.Edit
public import T31.Safety

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Packed
open Words

theorem predHit (x j : Nat) (hit : x.testBit j = true) :
    (x-1).testBit j = true ↔ ∃ k, k<j ∧ x.testBit k = true := by
  induction j generalizing x with
  | zero =>
    simp only [Nat.testBit_zero,decide_eq_true_eq] at *
    constructor
    · intro; omega
    · rintro ⟨_,h,_⟩; omega
  | succ j ih =>
    rw [Nat.testBit_succ] at hit ⊢
    by_cases q : x.testBit 0 = true
    · have h := q
      rw [Nat.testBit_zero,decide_eq_true_eq] at h
      rw [show (x-1)/2=x/2 by omega,hit]
      exact ⟨fun _ => ⟨0,by omega,q⟩,fun _ => rfl⟩
    · have h := q
      rw [Nat.testBit_zero,decide_eq_true_eq] at h
      rw [show (x-1)/2=x/2-1 by omega,ih _ hit]
      constructor
      · rintro ⟨k,lt,b⟩
        exact ⟨k+1,by omega,by rwa [Nat.testBit_succ]⟩
      · rintro ⟨k,lt,b⟩
        cases k with
        | zero => contradiction
        | succ k => exact ⟨k,by omega,by rwa [←Nat.testBit_succ]⟩

def prev (w x : Nat) := (Words.guard w ||| x)-ones31 w
def peel (w x : Nat) := x &&& prev w x
def many (w x : Nat) := nz w (peel w x)
def three (w x : Nat) := many w (peel w x)

variable {w x i j k : Nat}

theorem lanePrev (s : Small w x) (hi : i<w) :
    lane (prev w x) i = 2147483648 + lane x i - 1 := by
  have cmp (r : Nat) (hr : r<w) : lane (ones31 w) r ≤ lane (Words.guard w ||| x) r := by
    rw [laneOne hr,markedLane hr s]
    omega
  have fw : FitsWord w (ones31 w) := by
    simpa only [Nat.mul_one] using repeatSmall w (by decide : 1<4294967296)
  rw [prev,laneSub (wordOrder fw cmp) (fun u hu => cmp u (by omega)),markedLane hi s,laneOne hi]

theorem framed (s : Small w x) (hi : i<w) (hj : j<31) :
    (2147483648 + lane x i : Nat).testBit j = bit x i j := by
  change (2^31*1 + lane x i : Nat).testBit j = _
  rw [Nat.testBit_two_pow_mul_add _ (s i hi : lane x i<2^31),if_pos hj,laneBit _ _ (by omega)]

theorem previousHit (s : Small w x) (hi : i<w) (hj : j<31) (hit : bit x i j = true) :
    bit (prev w x) i j = true ↔ ∃ k, k<j ∧ bit x i k = true := by
  have q := (framed s hi hj).trans hit
  rw [←laneBit _ _ (by omega),lanePrev s hi,predHit _ _ q]
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨k,hk,(framed s hi (by omega)).symm.trans h⟩
  · rintro ⟨k,hk,h⟩
    exact ⟨k,hk,(framed s hi (by omega)).trans h⟩

theorem peelBit (s : Small w x) (hi : i<w) (hj : j<32) :
    bit (peel w x) i j = true ↔ bit x i j = true ∧ ∃ k, k<j ∧ bit x i k = true := by
  rw [peel,andBit]
  by_cases q : bit x i j = true
  · have l : j<31 := by
      by_cases m : j=31
      · subst j; exact False.elim (Bool.false_ne_true ((smallBit s hi).symm.trans q))
      · omega
    rw [previousHit s hi l q]
  · simp [q]

theorem chosenBit (s : Small w x) (hi : i<w) (hj : j<31) :
    bit (chosen w x) i j = true ↔ bit x i j = true ∧ ∀ k, k<j → bit x i k = false := by
  have both : bit (chosen w x) i j =
      (bit x i j && (bit (Words.guard w ||| x) i j ^^ bit (prev w x) i j)) := by
    simp only [bit,chosen,prev,Nat.testBit_and,Nat.testBit_xor]
  have atTop : bit (Words.guard w ||| x) i j = bit x i j := by
    rw [←laneBit _ _ (by omega),markedLane hi s,framed s hi hj]
  rw [both,atTop,Bool.and_eq_true_iff]
  by_cases q : bit x i j = true
  · simp only [q,eq_self,true_and]
    have same : (true ^^ bit (prev w x) i j) = true ↔ ¬bit (prev w x) i j = true := by
      cases bit (prev w x) i j <;> decide
    rw [same,previousHit s hi hj q]
    constructor
    · exact fun h k hk => Bool.eq_false_iff.mpr (fun z => h ⟨k,hk,z⟩)
    · rintro h ⟨k,hk,h1⟩; exact Bool.false_ne_true ((h k hk).symm.trans h1)
  · simp [q]

theorem chosenPoint (s : Small w x) (hi : i<w) (hk : k<31)
    (live : bit (chosen w x) i k = true) : Point (chosen w x) i k := by
  intro j hj
  constructor
  · intro test
    have low : j < 31 := by
      by_cases m : j=31
      · subst j; exact False.elim (Bool.false_ne_true ((smallBit (lowAnd s _) hi).symm.trans test))
      · omega
    obtain ⟨b,rest⟩ := (chosenBit s hi hk).mp live
    obtain ⟨c,left⟩ := (chosenBit s hi low).mp test
    rcases Nat.lt_trichotomy k j with l|e|g
    · exact False.elim (Bool.false_ne_true ((left k l).symm.trans b))
    · exact e
    · exact False.elim (Bool.false_ne_true ((rest j g).symm.trans c))
  · rintro rfl; exact live

theorem manyBit (s : Small w x) (hi : i<w) (hj : j<32) :
    bit (many w x) i j = true ↔
      ∃ b, b<32 ∧ bit x i b = true ∧ ∃ a, a<b ∧ bit x i a = true := by
  rw [many,nonzeroIff hi hj (show Small w (peel w x) from lowAnd s _)]
  constructor <;> rintro ⟨b,hb,h⟩ <;> refine ⟨b,hb,?_⟩
  · exact (peelBit s hi hb).mp h
  · exact (peelBit s hi hb).mpr h

theorem threeBit (s : Small w x) (hi : i<w) (hj : j<32) :
    bit (three w x) i j = true ↔ ∃ c, c<32 ∧ bit x i c = true ∧
       ∃ b, b<c ∧ bit x i b = true ∧ ∃ a, a<b ∧ bit x i a = true := by
  rw [three,manyBit (show Small w (peel w x) from lowAnd s _) hi hj]
  constructor
  · rintro ⟨c,hc,h,b,hb,l⟩
    exact ⟨c,hc,((peelBit s hi hc).mp h).1,b,hb,(peelBit s hi (by omega)).mp l⟩
  · rintro ⟨c,hc,h,b,hb,l⟩
    exact ⟨c,hc,(peelBit s hi hc).mpr ⟨h,b,hb,l.1⟩,b,hb,(peelBit s hi (by omega)).mpr l⟩

end T31.Search.Packed
