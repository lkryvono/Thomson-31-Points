module
meta import T31Reader
public import T31.OptSwap
public import T31.OptFast

@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

-- A record supplies a joint key and fee. The first matching fee wins.
def rawKey (z : Nat) := Nat.land z 262143
theorem rawSmall (z : Nat) : rawKey z<2^18 :=
  Nat.lt_of_le_of_lt (show z &&& 262143≤262143 from Nat.and_le_right) (by decide)

def fee (z : Nat) := readNat z 18 20
def line (z k : Nat) := z >>> (40*k)
def printed (z n : Nat) : P.Entry := fun q f =>
  ∃ k, k<n ∧ rawKey (line z k)=q ∧ fee (line z k)=f

def TableOK (t : Tables31) (T : Target) (r : Rates) (z n : Nat) :=
  P.TableOK (admissible t T r) (printed z n) r.base r.stride

structure Ledger where
  filled : Nat
  due : Nat
  rest : Nat

def addHit (hit old : Nat) := Nat.xor old (Nat.lor old hit)

theorem addEq (hit old : Nat) : addHit hit old=cut hit old := by
  change old ^^^ (old ||| hit) = (hit ||| old) ^^^ old
  rw [Nat.or_comm old hit,Nat.xor_comm]

def credit (m : Nat) (find : Nat → Nat) (s : Ledger) : Ledger :=
  let hit := find (rawKey s.rest)
  let new := Nat.lor s.filled hit
  let fresh := Nat.xor s.filled new
  ⟨new, Nat.add s.due (Nat.mul (fast m fresh) (fee s.rest)), Nat.shiftRight s.rest 40⟩

def audit (m : Nat) (find : Nat → Nat) (z : Nat) (n : Nat) :=
  Nat.rec (motive:=fun _ => Ledger) ⟨0,0,z⟩ (fun _ x => credit m find x) n

-- Explicit arguments avoid passing any dynamic data to the proof.
structure Tab where
  m : Nat
  z : Nat
  find : Nat → Nat

namespace Tab
variable (a : Tab)
def run := audit a.m a.find a.z
def fresh (k : Nat) := addHit (a.find (rawKey (a.run k).rest)) (a.run k).filled
def payAt (b : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => payAt b k + if (a.fresh k).testBit b then fee (a.run k).rest else 0

variable {k b : Nat}
theorem tailEq (k : Nat) : (a.run k).rest=line a.z k := by
  induction k with
  | zero => change a.z=line a.z 0;simp [line]
  | succ k ih =>
    change (a.run k).rest >>> 40 = _
    rw [ih,line,line,show 40*(k+1)=40*k+40 by omega,Nat.shiftRight_add]

theorem freshEq (k b : Nat) :
    (a.fresh k).testBit b=((a.find (rawKey (a.run k).rest)).testBit b &&
      !(a.run k).filled.testBit b) := by rw [fresh,addEq,clearBit]

theorem unused (e : (a.run k).filled.testBit b=false) : a.payAt b k=0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((a.run k).filled ||| a.find (rawKey (a.run k).rest)).testBit b=false at e
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at e
    rw [payAt,ih e.1,freshEq,e.2,Bool.false_and,if_neg (by decide),Nat.add_zero]

theorem paidSmall (b k : Nat) : a.payAt b k≤1048575 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [payAt,freshEq]
    split
    next h =>
      rw [Bool.and_eq_true,Bool.not_eq_true'] at h
      rw [a.unused h.2,Nat.zero_add]
      exact Nat.le_of_lt_succ (readSmall _ _ 20)
    next => rwa [Nat.add_zero]

theorem inTable {q : Nat}
    (matchKey : ∀ u, u<2^18 → (a.find u).testBit b=true → u=q)
    (e : (a.run k).filled.testBit b=true) :
    printed a.z k q (a.payAt b k) := by
  induction k with
  | zero => change (0:Nat).testBit b=true at e; simp at e
  | succ k ih =>
    rw [payAt,freshEq]
    by_cases h : (a.run k).filled.testBit b=true
    · obtain ⟨j,hj,hq,hf⟩ := ih h
      exact ⟨j,by omega,hq,by simp [h,hf]⟩
    · have off := Bool.eq_false_iff.mpr h
      change ((a.run k).filled ||| a.find (rawKey (a.run k).rest)).testBit b=true at e
      rw [Nat.testBit_or,off,Bool.false_or] at e
      refine ⟨k,by omega,?_,?_⟩
      · rw [←a.tailEq]
        exact matchKey _ (rawSmall _) e
      · rw [←a.tailEq,a.unused off,e,off];simp
end Tab

end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

variable {i j k n m b x : Nat}

theorem sumLimit (l : List Nat) (f : Nat → Nat) (h : ∀ j, f j≤m) :
    (l.map f).sum≤l.length*m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h a)

theorem sumUpdate (l : List Nat) (f : Nat → Nat) (g : Nat → Bool) (x : Nat) :
    (l.map fun j => f j + if g j then x else 0).sum =
      (l.map f).sum + (l.filter g).length*x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,List.filter_cons]
    split <;> (try simp only [List.length_cons,Nat.succ_mul]) <;> omega

namespace Tab
variable (a : Tab)
def subtotal (i k : Nat) :=
  ((List.range 32).map fun j => a.payAt (32*i+j) k).sum

theorem subSmall (i k : Nat) : a.subtotal i k≤33554400 := by
  have t := sumLimit (List.range 32) (fun j => a.payAt (32*i+j) k)
    (fun j => a.paidSmall _ _)
  rw [List.length_range] at t
  exact t

theorem subAdd (hi : i<a.m) (k : Nat) :
    a.subtotal i (k+1)=a.subtotal i k + lane (count a.m (a.fresh k)) i * fee (a.run k).rest := by
  rw [popExact hi]
  unfold subtotal
  simp only [payAt]
  exact sumUpdate _ (fun j => a.payAt (32*i+j) k) (fun j => bit (a.fresh k) i j) _

theorem feeCount (hi : i<a.m) (k : Nat) :
    lane (count a.m (a.fresh k)*fee (a.run k).rest) i =
      lane (count a.m (a.fresh k)) i*fee (a.run k).rest := by
  apply laneTimes
  intro j hj
  have sm : fee (a.run k).rest≤1048575 := Nat.le_of_lt_succ (readSmall _ _ 20)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (countMax (by omega : j<a.m) _) sm) (by decide)

theorem dueEq (k : Nat) (hi : i<a.m) :
    lane (a.run k).due i=a.subtotal i k := by
  induction k generalizing i with
  | zero =>
    change lane 0 i=_
    rw [laneZero,subtotal]
    simp only [payAt];rfl
  | succ k ih =>
    change lane ((a.run k).due + fast a.m (a.fresh k)*fee (a.run k).rest) i=_
    rw [fastEq,laneAdd,ih hi,a.feeCount hi,a.subAdd hi]
    intro j hj
    have q : j<a.m := by omega
    rw [ih q,a.feeCount q,←a.subAdd q]
    exact Nat.lt_of_le_of_lt (a.subSmall _ _) (by decide)
end Tab

end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

def halves (w x : Nat) :=
  let v := x &&& Words.rep (2*w)
  v + (v >>> 32)

variable {i j w x y b n r : Nat}
theorem atRep (hi : i<w) (x : Nat) :
    lane (x &&& Words.rep w) i=lane x i := by
  apply laneExt (laneLt _ _) (laneLt _ _)
  intro j hj
  rw [laneBit _ _ hj,laneBit _ _ hj,bit,Nat.testBit_and,
    show (Words.rep w).testBit (32*i+j)=true from inWidth hi _ hj,Bool.and_true];rfl

theorem nextLane (x i : Nat) : lane (x >>> 32) i=lane x (i+1) := by
  rw [laneSuc,Nat.shiftRight_eq_div_pow]

theorem repFits (x w : Nat) : FitsWord w (x &&& Words.rep w) :=
  fitRight _ (repeatSmall _ (by decide : 4294967295<4294967296))

theorem halvesSpec (h : ∀ i, i<2*w → lane x i≤b) (sm : b≤33554400)
    (hi : i<2*w) :
    lane (halves w x) i=lane x i+lane (x &&& Words.rep (2*w)) (i+1) ∧ lane (halves w x) i≤2*b := by
  have aux (j : Nat) : lane (x &&& Words.rep (2*w)) j≤b := by
    by_cases q : j<2*w
    · rw [atRep q];exact h j q
    · rw [Star.off (repFits _ _) (by omega)];exact Nat.zero_le _
  unfold halves
  dsimp only
  rw [laneAdd,nextLane,atRep hi]
  · have := h i hi;have := aux (i+1); omega
  · intro j hj
    rw [nextLane]
    have := aux j;have := aux (j+1);omega

theorem halvesEq (h : ∀ i, i<2*w → lane x i≤b) (sm : b≤33554400) (hi : i<w) :
    lane (halves w x) (2*i)=lane x (2*i)+lane x (2*i+1) := by
  rw [(halvesSpec h sm (by omega : 2*i<2*w)).1,atRep (by omega)]

def fees (a : Tab) (i k j : Nat) := a.payAt (64*i+j) k

theorem due64 (a : Tab) (m : a.m=2*w) (hi : i<w) (k : Nat) :
    lane (halves w (a.run k).due) (2*i)=((List.range 64).map (fees a i k)).sum := by
  have bound (j) (hj : j<2*w) : lane (a.run k).due j≤33554400 := by
    rw [a.dueEq k (by omega)]
    exact a.subSmall _ _
  rw [halvesEq bound (by decide) hi,a.dueEq k (by omega),a.dueEq k (by omega),
    show 64=32+32 by rfl,List.range_add,List.map_append,List.sum_append,List.map_map]
  simp only [Tab.subtotal,Function.comp_def,fees,show 32*(2*i)=64*i by omega,
    show 32*(2*i+1)=64*i+32 by omega,Nat.add_assoc]
  rfl

theorem count64 (hi : i<w) (x : Nat) :
    lane (halves w (count (2*w) x)) (2*i)=((List.range 64).filter (piBit x i)).length := by
  rw [halvesEq (fun _ q => countMax q x) (by decide) hi,popExact (by omega),popExact (by omega),
    show 64=32+32 by rfl,List.range_add,List.filter_append,List.length_append,
    List.filter_map,List.length_map]
  simp only [bit,piBit,Function.comp_def,show 32*(2*i)=64*i by omega,
    show 32*(2*i+1)=64*i+32 by omega,Nat.add_assoc]
  rfl

end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

open T31.Net
variable {i j w x y b n r h : Nat}

def pad (h x : Nat) := widen31 h (mask31 (Nat.shiftLeft 64 h)) (x &&& Words.rep (2^h))

theorem padEven (hi : i<2^h) (x : Nat) : lane (pad h x) (2*i)=lane x i := by
  apply laneExt (laneLt _ _) (laneLt _ _)
  intro j hj
  rw [laneBit _ _ hj,bit,show 32*(2*i)+j=64*i+j by omega,pad,
    wideExp h _ (repFits x _) _ hi _ (by omega),decide_eq_true hj,Bool.true_and,
    laneBit _ _ hj,Nat.testBit_and,show (Words.rep (2^h)).testBit (32*i+j)=true from inWidth hi _ hj,Bool.and_true];rfl

theorem padOdd (hi : i<2^h) (x : Nat) : lane (pad h x) (2*i+1)=0 := by
  apply laneExt (laneLt _ _) (by decide)
  intro j hj
  rw [laneBit _ _ hj,bit,show 32*(2*i+1)+j=64*i+(32+j) by omega,pad,
    wideExp h _ (repFits x _) _ hi _ (by omega),decide_eq_false (by omega),Bool.false_and,Nat.zero_testBit]

theorem padMax (hi : i<2*2^h) (mx : ∀ i, i<2^h → lane x i≤b) : lane (pad h x) i≤b := by
  rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with e|e
  · rw [e,padEven (by omega)]
    exact mx _ (by omega)
  · rw [e,padOdd (by omega)]
    exact Nat.zero_le _

def restrict (w x : Nat) := x &&& Words.low w

theorem limitAt (hi : i<w) (x : Nat) : lane (restrict w x) i≤lane x i := by
  rw [restrict,laneAnd];exact Nat.and_le_left

theorem limited (w x : Nat) : Small w (restrict w x) := by
  intro i hi
  rw [restrict,laneAnd,Words.low,laneRepeat hi (by decide)]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem fitsLimit (w x : Nat) : FitsWord w (restrict w x) :=
  fitRight _ (repeatSmall _ (by decide : 2147483647<4294967296))

theorem overAt (hi : i<w) (mx : Small w y) (a : Live b i)
    (ok : cut b (over w (restrict w x) y)=0) : lane y i<lane x i := by
  have act : bit (over w (restrict w x) y) i 0=true := keepBit ok (a 0 (by decide))
  rw [testOver hi (by decide) (fitsLimit _ _) (limited _ _) mx,decide_eq_true_eq] at act
  exact Nat.lt_of_lt_of_le act (limitAt hi _)

end
end T31.Search.Packed.Wild
