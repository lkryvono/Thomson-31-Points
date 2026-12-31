module
meta import T31Reader
public import T31.StarBank

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

structure Interval (a : Job) (k i : Nat) : Prop where
  live : Live a.heads k
  start : k≤i
  width : i<a.w
  block : ∀ j, k<j → j≤i → Blank a.heads j
structure Entry (a : Job) (k i c : Nat) : Prop extends Interval a k i where
  lt : c<31
  point : Point a.v i c

variable {a : Job} {k i c j : Nat}
namespace Checked
variable (C : Checked a)
include C
theorem chosenLow : Small a.w a.v := lowAnd C.todo _
theorem residue : Small a.w a.rest := lowXor C.todo C.chosenLow
theorem pick (h : Interval a k i) : ∃ c, Entry a k i c ∧ bit a.todo i c=true := by
  have yes : bit (nz a.w a.v) i 0 = true := by
    rw [C.has]
    exact inWidth h.width _ (by decide)
  obtain ⟨c,hc,p⟩ := (nonzeroIff h.width (by decide) C.chosenLow).mp yes
  have lt := lowOfSet C.chosenLow h.width hc p
  exact ⟨c,⟨h,lt,chosenPoint C.todo h.width lt p⟩,(chosenBit C.todo h.width lt).mp p |>.1⟩

theorem earlier : Small a.w a.prev := by
  apply smallFrom
  intro i hi
  rw [Job.prev,bit,Nat.testBit_and,Nat.testBit_shiftLeft]
  cases i with
  | zero => rfl
  | succ i =>
    have p : a.rest.testBit (32*i+31)=false := smallBit C.residue (by omega)
    rw [show 32*(i+1)+31-32=32*i+31 by omega,p,Bool.and_false,Bool.false_and]

theorem further (hi : i<a.w) (ne : lane a.rest i≠0) : i+1<a.w := by
  apply Classical.byContradiction
  intro no
  apply ne
  apply bitZero.mpr
  intro j hj
  have e := congrArg (fun x : Nat => x.testBit j) C.stop
  change (a.rest >>> ((a.w-1)*32)).testBit j = (0:Nat).testBit j at e
  rw [Nat.testBit_shiftRight,Nat.zero_testBit,show (a.w-1)*32+j=32*i+j by omega] at e
  exact e

theorem advance (h : Interval a k i) (ne : lane a.rest i≠0) :
    Interval a k (i+1) ∧ lane a.todo (i+1)=lane a.rest i := by
  have hi := C.further h.width ne
  have eq : lane a.prev (i+1)=lane a.rest i := by
    apply laneExt (laneLt _ _) (laneLt _ _)
    intro j hj
    have g : a.all.testBit (32*(i+1)+j)=true := inWidth hi _ hj
    rw [laneBit _ _ hj,laneBit _ _ hj,Job.prev,bit,Nat.testBit_and,g,Bool.and_true,
      Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,bit,
      show 32*(i+1)+j-32=32*i+j by omega]
  have blank : Blank a.head (i+1) := by
    intro j hj
    change bit a.head (i+1) j=false
    rw [Bool.eq_false_iff,Ne,Job.head,flipBit hi hj,testNZ hi hj C.earlier,eq,
      decide_eq_true ne]
    decide
  constructor
  · rw [C.starts] at blank
    refine ⟨h.live,by have := h.start;omega,hi,?_⟩
    intro j hk hj
    by_cases q : j=i+1
    · exact q.symm ▸ blank
    exact h.block _ hk (by omega)
  · have z : lane (a.prev ^^^ a.todo) (i+1)=0 := by
      apply bitZero.mpr
      intro j hj
      apply Bool.eq_false_iff.mpr
      intro hit
      have m := (cutBit _ _ _ _).mpr ⟨hit,blank j hj⟩
      change bit (cut (a.prev ^^^ a.todo) a.head) (i+1) j=true at m
      rw [C.next,bit,Nat.zero_testBit] at m
      contradiction
    rw [laneXor] at z
    exact (xorMatch z).symm.trans eq

theorem shrink (e : Entry a k i c) (hj : j<31) (p : bit a.rest i j=true) :
    bit a.todo i j=true ∧ j≠c := by
  have hi := e.width
  have lt := e.lt
  have m := (chosenBit C.todo hi e.lt).mp
    ((e.point c (by omega)).mpr rfl)
  rw [Job.rest,bit,Nat.testBit_xor] at p
  change (bit a.todo i j ^^ bit a.v i j) = true at p
  by_cases q : j=c
  · subst j
    rw [m.1,(e.point c (by omega)).mpr rfl] at p
    contradiction
  · have off : bit a.v i j=false :=
      Bool.eq_false_iff.mpr (fun z => q ((e.point j (by omega)).mp z).symm)
    rw [off,Bool.xor_false] at p
    exact ⟨p,q⟩
end Checked
end
end T31.Search.Packed.Star
