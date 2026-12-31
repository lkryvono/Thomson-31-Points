module
meta import T31Reader
public import T31.StarExclusion

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Relay
noncomputable section

-- A parent with child jobs needs a second view of its archive.
-- Its five extra columns are recomputed from branch output, never read.
structure Side where
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  cap6 : Nat

def add (s : Side) (y : State31) (w : Nat) : Side :=
  let push := fun x z => combine x (z &&& mask31 (32*w)) w
  ⟨push s.h0 y.h0,push s.h1 y.h1,push s.h2 y.h2,push s.h3 y.h3,push s.cap6 y.cap6⟩

def join (x : State31) (s : Side) : State31 :=
  {x with h0:=s.h0,h1:=s.h1,h2:=s.h2,h3:=s.h3,cap6:=s.cap6}

def clipped (w : Nat) (y : State31) (c : Col) :=
  if keep c then col y c else col y c &&& mask31 (32*w)

def extended (x : State31) (s : Side) (y : State31) (w : Nat) :=
  join (book x y w) (add s y w)

def Item (row : Row) (x : State31) := ∃ i, Live x.paid i ∧ row=payload x i

variable {x y : State31} {s : Side} {i j w : Nat} {row : Row}

theorem extendCol (x : State31) (s : Side) (y : State31) (w : Nat) (c : Col)
    (hc : c≠.lane) : col (extended x s y w) c =
       combine (col (join x s) c) (clipped w y c) w := by
  cases c <;> first | rfl | contradiction

theorem maskValue (n : Nat) : mask31 n=2^n-1 := by
  change (1 <<< n)-1=2^n-1
  rw [Nat.shiftLeft_eq,Nat.one_mul]

theorem clipSmall (y : State31) (c : Col) (hi : i<w) (hj : j<32) :
    (clipped w y c).testBit (32*i+j)=(col y c).testBit (32*i+j) := by
  unfold clipped
  split
  · rfl
  rw [maskValue]
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega),Bool.and_true]

theorem clipLarge (f : Fits w y) (c : Col) (i j : Nat) :
    (clipped w y c).testBit (32*(w+i)+j)=false := by
  unfold clipped
  split
  next h => exact f.1 c h _ (by omega)
  rw [maskValue]
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_false (by omega),Bool.and_false]

theorem payloadExt (h : ∀ c, c ≠ .lane → ∀ j, j<32 →
    (col x c).testBit (32*i+j)=(col y c).testBit (32*w+j)) :
    payload x i=payload y w := by
  funext c j
  cases c <;> first | rfl | exact h _ (by intro z; cases z) j.val j.isLt

theorem enter (x : State31) (s : Side) (f : Fits w y) (live : Live y.paid i) :
    Item (payload y i) (extended x s y w) := by
  have hi := f.2 true i live
  refine ⟨i,fun j hj => ?_,payloadExt ?_⟩
  · change (combine x.paid y.paid w).testBit _=true
    rw [comboBelow hi hj,live j hj]
  intro c hc j hj
  rw [extendCol _ _ _ _ _ hc,comboBelow hi hj,clipSmall y c hi hj]

theorem retain (f : Fits w y) (h : Item row (join x s)) :
    Item row (extended x s y w) := by
  obtain ⟨i,live,rfl⟩ := h
  refine ⟨w+i,fun j hj => ?_,payloadExt ?_⟩
  · change (combine x.paid y.paid w).testBit _=true
    change Live x.paid i at live
    rw [comboAbove hj,live j hj,Bool.true_or]
  intro c hc j hj
  rw [extendCol _ _ _ _ _ hc,comboAbove hj,clipLarge f c,Bool.or_false]

end
end T31.Search.Packed.Relay
