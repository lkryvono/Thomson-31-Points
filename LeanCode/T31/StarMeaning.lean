module
meta import T31Reader
public import T31.StarBytes
public import T31.Price31

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

def numeral (letters : Nat → Nat) : Nat → Nat
 | 0 => 0
 | j+1 => numeral letters j * 6 + letters j

def keyCode (t : Tables31) (l c d f g w : Nat) :=
  w*256 ||| (f ||| g*2)*4 ||| (location t c+(d-4)*3)*16 ||| l

-- Zero is a wildcard. A nonzero digit d means degree d+3.
def Compatible (T : Target) (x digit f g : Nat) : Prop :=
  digit=T.deg x-3 ∨ (digit=0 ∧ (T.deg x=5 ∨ T.deg x=6 ∨
    (T.deg x=4 ∧ f=1) ∨ (T.deg x=7 ∧ g=1)))

def allows (t : Tables31) (T : Target) : P.PartialKey := fun l c key =>
  ∃ (u z : Nat → Nat) (f g : Nat), Cyclic T c u ∧ f≤1 ∧ g≤1 ∧
    (∀ i, i<T.deg c → Compatible T (u i) (z i) f g) ∧
    key=keyCode t l c (T.deg c) f g (numeral z (T.deg c))

variable {a : Job} {k i j g c x l z w n m : Nat} {T : Target} {v : View} {row : Row}

theorem radix {letters : Nat → Nat} (good : ∀ i, i<n → letters i<6) :
    numeral letters n < 6^n := by
  induction n with
  | zero => simp [numeral]
  | succ n ih =>
    rw [numeral,Nat.pow_succ]
    have := ih (fun i hi => good _ (by omega))
    have := good n (by omega)
    omega

theorem keyRange {t : Tables31} (hc : c<31) (hl : l<4) (m : allows t T l c x) : x<2^29 := by
  obtain ⟨u,z,f,g,r,lf,lg,ok,rfl⟩ := m
  have sm : ∀ j, j<T.deg c → z j<6 := by
    intro j hj
    have := T.degrees _ (r.1.bound _ hj)
    rcases ok _ hj with h|h
    · omega
    · have := h.1;omega
  have bd := (T.degrees _ hc).2
  have := Nat.lt_of_lt_of_le (radix sm) (Nat.pow_le_pow_right (by decide) bd)
  have f4 : (f ||| g*2)<4 := Nat.or_lt_two_pow (n:=2) (by omega) (by omega)
  have := locRange t c
  unfold keyCode
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (by omega) (by omega))
    (by omega)) (by omega)

def clue (v : View) (u : Nat → Nat) (j : Nat) := v.lab (u j)-3

namespace Reads
variable (p : Reads a i T v row) (e : Entry a k i c)
    {u : Nat → Nat} (tr : Trail T c u)
include p tr
theorem compatible (h : j<T.deg c) :
    Compatible T (u j) (clue v u j) (lane (a.avail 0 a.t.d4) i) (lane (a.avail 3 a.t.d7) i) := by
  have lo := tr.bound j h
  by_cases q : v.lab (u j)=0
  · have free := p.proper.real.openLab lo (.inr q)
    refine .inr ⟨by simp [clue,q],?_⟩
    have d := T.degrees _ lo
    have no : T.deg (u j)≠8 := fun z => p.noEight (z ▸ free)
    by_cases four : T.deg (u j)=4
    · exact .inr (.inr (.inl ⟨four,(p.availEq (by decide : 0<4)).mpr (by rw [four] at free;exact free)⟩))
    by_cases seven : T.deg (u j)=7
    · exact .inr (.inr (.inr ⟨seven,(p.availEq (by decide : 3<4)).mpr (by rw [seven] at free;exact free)⟩))
    omega
  · exact .inl (congrArg (· - 3) (p.proper.real.exactLab (p.proper.occ _ q) q))
include e

theorem numeralEq (points : ∀ j, j<T.deg c → Point (a.curr j) i (u j)) :
    lane (a.word 8) i = numeral (clue v u) (T.deg c) := by
  have bd := (T.degrees _ e.lt).2
  have atN (n : Nat) (hn : n≤8) :
      lane (a.word n) i=numeral (clue v u) (min n (T.deg c)) := by
    induction n with
    | zero => simp [Job.word,numeral]
    | succ n ih =>
      rw [p.ok.wordCalc p.width hn,(p.heightEq e).2,ih (by omega)]
      by_cases h : n<T.deg c
      · rw [if_pos h,show min n (T.deg c)=n by omega,show min (n+1) (T.deg c)=n+1 by omega,numeral]
        have l := p.letterValue (p.ok.currSmall n) (tr.bound n h) (points _ h) (by decide : 1≤4)
        rw [Job.letter,l,clue]
        split
        · omega
        next ne =>
          have := p.proper.real.exactLab (p.proper.occ _ ne) ne
          have := T.degrees _ (tr.bound n h)
          omega
      · rw [if_neg h,show min n (T.deg c)=T.deg c by omega,show min (n+1) (T.deg c)=T.deg c by omega]
  rw [atN _ (by decide),show min 8 (T.deg c)=T.deg c by omega]
omit tr in
theorem levelEq : lane (a.level (radius a.t)) i = location a.t c+(T.deg c-4)*3 := by
  rw [levelAt p.ok.toChecked p.width,whereAt p.ok e,(p.heightEq e).2]
  have bd := T.degrees _ e.lt
  have eq : ((T.deg c+4) &&& 7)=T.deg c-4 := by
    rcases (show T.deg c=4 ∨ T.deg c=5 ∨ T.deg c=6 ∨ T.deg c=7 ∨ T.deg c=8 by omega)
      with h|h|h|h|h <;> rw [h] <;> decide
  rw [eq]

omit tr in
theorem means (law : Rotation T) :
    allows a.t T (lane a.s.lane i) c (lane (a.query (radius a.t)) i) := by
  obtain ⟨u,tour,points⟩ := p.path e
  refine ⟨u,clue v u,_,_,tour.cyclic e.lt law,singleAv _ _ _ p.width,singleAv _ _ _ p.width,
    fun j hj => p.compatible tour hj,?_⟩
  rw [queryAt p.ok.toChecked _ p.width,p.numeralEq e tour points,p.levelEq e,avAt _ p.width]
  rfl
end Reads
end
end T31.Search.Packed.Star
