module
meta import T31Reader
public import T31.StarRadius
public import T31.StarCycle

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

variable {a : Job} {k i j g c x l z w n m : Nat} {T : Target} {v : View} {row : Row}

def location (t : Tables31) (c : Nat) :=
  if c=0 then 0 else if c≤rootDegree t then 1 else 2

theorem rootRange (t : Tables31) : 4≤rootDegree t ∧ rootDegree t≤8 := by
  unfold rootDegree
  split <;> first | decide | split <;> first | decide | split <;> decide

theorem locRange (t : Tables31) (c : Nat) : location t c≤2 := by
  unfold location
  split <;> first | decide | split <;> decide

theorem placeLT (a : Job) (z : Nat) (hi : i<a.w) : lane (a.tyBit z) i≤1 := by
  rw [Job.tyBit,Job.o,laneAnd,laneOne hi]
  exact Nat.and_le_right

theorem site (a : Job) (m : Nat) (hi : i<a.w) : lane (a.loc m) i =
    lane (a.tyBit a.o) i + lane (a.tyBit (a.o*m)) i := by
  apply laneAdd
  intro j hj
  have := placeLT a a.o (show j<a.w by omega)
  have := placeLT a (a.o*m) (show j<a.w by omega)
  omega

theorem siteLT (a : Job) (m : Nat) (hi : i<a.w) : lane (a.loc m) i≤2 := by
  rw [site _ _ hi]
  exact Nat.add_le_add (placeLT _ _ hi) (placeLT _ _ hi)

theorem siteFits (a : Job) (m : Nat) : FitsWord a.w (a.loc m) := by
  have ok (x) : FitsWord a.w (a.tyBit x) := fitRight _ (fitOne _)
  apply fitAdd (ok _) (ok _)
  intro j hj
  have := placeLT a a.o hj
  have := placeLT a (a.o*m) hj
  omega

theorem siteLow (C : Sound a) (e : Entry a k i c) (lo : n≤10) :
    lane (a.tyBit (a.o*(2^n-1))) i = if c<n then 0 else 1 := by
  have clt := e.lt
  have lt : 2^n-1 < 4294967296 := by have : 2^n ≤ 2^10 := Nat.pow_le_pow_right (by decide) lo; omega
  have m : bit (nz a.w (a.v &&& (a.o*(2^n-1)))) i 0 = true ↔ c<n := by
    rw [nonzeroIff e.width (by decide) (lowAnd C.chosenLow _)]
    constructor
    · rintro ⟨j,hj,b⟩
      rw [andBit,e.point _ hj,Job.o,repeatBit e.width hj lt,Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq] at b
      exact b.1.symm ▸ b.2
    · intro l
      refine ⟨c,by omega,?_⟩
      rw [andBit,e.point _ (by omega),Job.o,repeatBit e.width (by omega) lt,
        Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact ⟨rfl,l⟩
  have eq := flipBit e.width (by decide : 0<32) (nz a.w (a.v &&& (a.o*(2^n-1))))
  have q : bit (flip a.w (nz a.w (a.v &&& (a.o*(2^n-1))))) i 0 = true ↔ ¬c<n := by
    rw [eq,Bool.eq_false_iff,Ne,m]
  have z : a.tyBit (a.o*(2^n-1)) = flip a.w (nz a.w (a.v &&& (a.o*(2^n-1)))) &&& ones31 a.w := rfl
  rw [z,bitOne _ e.width]
  by_cases h : c<n
  · rw [if_pos h,Bool.eq_false_iff.mpr (fun x => (q.mp x) h)]
    rfl
  · rw [if_neg h,q.mpr h]
    rfl

theorem whereAt (C : Sound a) (e : Entry a k i c) :
    lane (a.loc (radius a.t)) i = location a.t c := by
  have lt := rootRange a.t
  have one := siteLow C e (by decide : 1≤10)
  rw [show 2^1-1=1 by rfl,Nat.mul_one] at one
  rw [site _ _ e.width,one,radius,siteLow C e (by omega),location]
  repeat' first | omega | split

theorem highBound (C : Checked a) (hi : i<a.w) : lane a.h i ≤ 32 := by
  rw [C.height,popExact hi]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem lowLevel (a : Job) (hi : i<a.w) :
    lane ((a.h+a.o*4) &&& (a.o*7)) i ≤ 7 := by
  rw [laneAnd,Job.o,laneRepeat hi (by decide)]
  exact Nat.and_le_right

theorem levelAt (C : Checked a) (hi : i<a.w) (m : Nat) : lane (a.level m) i =
    lane (a.loc m) i + ((lane a.h i+4) &&& 7)*3 := by
  have eq (j : Nat) (hj : j<a.w) :
      lane (((a.h+a.o*4) &&& (a.o*7))*3) j = lane ((a.h+a.o*4) &&& (a.o*7)) j *3 :=
    laneTimes (fun l hl => by have := lowLevel a (show l<a.w by omega);omega)
  have ex (j : Nat) (hj : j<a.w) : lane a.h j + lane (a.o*4) j < 4294967296 := by
    rw [Job.o,laneRepeat hj (by decide)]
    have := highBound C hj
    omega
  have hp : lane (a.h+a.o*4) i=lane a.h i+lane (a.o*4) i :=
    laneAdd (fun _ q => ex _ (Nat.lt_of_le_of_lt q hi))
  rw [Job.level,laneAdd,eq _ hi,laneAnd,hp,Job.o,laneRepeat hi (by decide),laneRepeat hi (by decide)]
  intro j hj
  have h : j<a.w := by omega
  rw [eq j h]
  have := lowLevel a h
  have := siteLT a m h
  omega

theorem levelLT (C : Checked a) (hi : i<a.w) (m : Nat) : lane (a.level m) i≤23 := by
  rw [levelAt C hi]
  have z : ((lane a.h i+4) &&& 7)≤7 := Nat.and_le_right
  have := siteLT a m hi
  omega

theorem levelFits (_C : Checked a) (m : Nat) : FitsWord a.w (a.level m) := by
  have e : FitsWord a.w (((a.h+a.o*4) &&& (a.o*7))*3) :=
    fitMul (fitRight _ (repeatSmall a.w (by decide : 7<4294967296))) (by
      intro i hi
      have := lowLevel a hi
      omega)
  apply fitAdd (siteFits _ _) e
  intro i hi
  rw [laneTimes (fun j hj => by have := lowLevel a (show j<a.w by omega);omega)]
  have := lowLevel a hi
  have := siteLT a m hi
  omega
end
end T31.Search.Packed.Star
