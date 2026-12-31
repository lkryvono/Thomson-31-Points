module
public import T31.Pilot.G2Atlas
public import T31.Pilot.G2Rates
@[expose] public section
noncomputable section
namespace G16.Bridge.Check
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census Finset
open T31.Search.Surface.Invoice Production Receipt31
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {D : Atlas} {h : Bool} {j w x y b : ℕ}

def strict (s : Sheet) : Bool := match s.shift with
 | none => false
 | some _ => true

theorem earned (s : Sheet) (w : ℕ) : earn (strict s) w = s.fee w := by
  unfold strict Sheet.fee
  cases s.shift <;> rfl

/-- Only unshifted credits may use the mirror of an oriented necklace. -/
def Matched (h : Bool) (x w : ℕ) : Prop :=
  Corresponds x w ∧ (h=true → x=w%2^48)
theorem direct (e : x=w%2^48) (h : Bool) (b : center x<5) : Matched h x w := by
  have c : center x = center w := by unfold Slip.center; omega
  refine ⟨⟨c,false,?_⟩,fun _ => e⟩
  intro i l
  change CAP.slot 4 w (i+1)=CAP.slot 4 x (i+1)
  rw [e]
  exact (CAP.slot_mod 4 w 12 (i+1) (by omega)).symm

theorem transplant {Y : Config} {A : Faceted Y} {i : T31.Label} {v : ℕ → T31.Label}
    (a : Actual A) (s : Seen A i x v) (m : Matched true x w) : Seen A i w v := by
  refine ⟨s.wheel,m.1.1.symm.trans s.mid,by rw [← m.1.1,s.num],?_⟩
  intro j hj
  rw [← s.letters j hj]
  change CAP.slot 4 w (j+1)=CAP.slot 4 x (j+1)
  rw [m.2 rfl]
  exact (CAP.slot_mod 4 w 12 (j+1) (by have := a.max i; omega)).symm

def mirror (x w : ℕ) :=
  Nat.beq (center x) (center w) &&
    T31.Lanes.every (fun i => Nat.beq (letter w i) (letter x (center x+3-i))) (center x+4)

def atom (k : ℕ) (b : Bool) := bif b then 1 <<< k else 0
theorem atom_true (z : (atom j h).testBit b=true) : b=j ∧ h=true := by
  cases h
  · simp [atom] at z
  · simp only [atom,cond_true,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
      decide_eq_true_eq] at z
    exact ⟨by first | exact z | exact z.symm,rfl⟩

def oneMark (D : Atlas) (h : Bool) (w y : ℕ) :=
  let f := Nat.mod y 65536
  let r := Nat.div y 65536
  let x := D.row f
  let first := atom f (Nat.beq x (Nat.mod w 281474976710656) && Nat.blt (center x) 5)
  bif h || Nat.beq f r then first else first ||| atom r (mirror (D.row r) w)

theorem oneMark_ok (z : (oneMark D h w y).testBit j=true) : Matched h (D.row j) w := by
  have first (v : (atom (Nat.mod y 65536)
      (Nat.beq (D.row (Nat.mod y 65536)) (Nat.mod w 281474976710656) &&
        Nat.blt (center (D.row (Nat.mod y 65536))) 5)).testBit j=true) :
      Matched h (D.row j) w := by
    obtain ⟨e,g⟩ := atom_true v
    rw [e]
    exact direct (Nat.beq_eq.mp (Bool.and_eq_true_iff.mp g).1) h
      (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp g).2)
  unfold oneMark at z
  dsimp only at z
  by_cases a : (h || Nat.beq (Nat.mod y 65536) (Nat.div y 65536))=true
  · rw [a,cond_true] at z
    exact first z
  rw [Bool.eq_false_iff.mpr a,cond_false,Nat.testBit_or] at z
  rcases Bool.or_eq_true_iff.mp z with p|p
  · exact first p
  obtain ⟨e,g⟩ := atom_true p
  rw [e]
  rw [mirror,Bool.and_eq_true,Nat.beq_eq] at g
  exact ⟨⟨g.1,true,fun i l => Nat.beq_eq.mp (T31.Lanes.all_true g.2 i l)⟩,
    fun u => False.elim (a (by simp [u]))⟩

def stamp (D : Atlas) (h : Bool) (data hints : ℕ) : ℕ → ℕ
 | 0 => 0
 | i+1 => stamp D h data hints i |||
   oneMark D h (Speed.field data 200 i) (Speed.field hints 32 i)

theorem stamped {data hints n : ℕ} (a : (stamp D h data hints n).testBit j=true) :
    ∃ i<n, Matched h (D.row j) (Speed.field data 200 i) := by
  induction n with
  | zero => simp [stamp] at a
  | succ n ih =>
    rw [stamp,Nat.testBit_or] at a
    rcases Bool.or_eq_true_iff.mp a with u|u
    · obtain ⟨i,l,ok⟩ := ih u
      exact ⟨i,by omega,ok⟩
    · exact ⟨n,by omega,oneMark_ok u⟩

end G16.Bridge.Check
end
