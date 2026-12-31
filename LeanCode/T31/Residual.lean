module
meta import T31Reader
public import T31.Signals

@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
namespace T31.Search
open Words

theorem muxBit {x y m z n : Nat} (link : z ^^^ mux m x y = 0) :
    z.testBit n = if m.testBit n then x.testBit n else y.testBit n := by
  rw [xorOK link,mux,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor]
  cases m.testBit n <;> cases x.testBit n <;> cases y.testBit n <;> rfl

theorem dupBitAux {w a b f e k : Nat} (ok : dupError w f a b e = 0)
    (re : (rep w).testBit k = true) (off : f.testBit k = false)
    (v : k ≥ 32) :
    a.testBit (k-32) = a.testBit k ∧ b.testBit (k-32) = b.testBit k ∧
    e.testBit (k-32) = e.testBit k := by
  have x := congrArg (fun u : Nat => u.testBit k) ok
  simp only [dupError,dif,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,
     Nat.zero_testBit,decide_eq_true v,re,off,Bool.true_and,Bool.false_or,Bool.false_xor] at x
  grind

namespace Controls
variable {t : Tables31} {s : State31} {h : Hints31} {p : Move31}
variable (C : Controls t s h p)
include C

theorem active : s.active = rep h.width := (xorOK C.filled).symm

theorem prevSafe : Safe h.width (previous h.width h.todo) := by
  intro i hi
  cases i with
  | zero =>
    rw [previous,Nat.testBit_and,Nat.testBit_shiftLeft,decide_eq_false (by decide : ¬(32*0+31 ≥ 32)),Bool.false_and,Bool.and_false]
  | succ i =>
    have absent : (low h.width).testBit (32*i+31) = false :=
      low_bit (show i < h.width by omega) (by decide)
    have m := congrArg (fun x : Nat => x.testBit (32*i+31)) (xorOK C.safe)
    simp only [Nat.testBit_or,absent,Bool.false_or] at m
    unfold previous
    rw [Nat.testBit_and,Nat.testBit_shiftLeft,show 32*(i+1)+31-32 = 32*i+31 by omega]
    simp [rest,← m]

theorem nextSlot {i j : Nat} (hi : i < h.width) (hj : j < 31)
    (live : h.todo.testBit (32*i+j) = true)
    (skip : (chosen h.width h.todo).testBit (32*i+j) = false) :
    i+1 < h.width ∧ Blank p.mask (i+1) ∧ h.todo.testBit (32*(i+1)+j) = true := by
  have more : (rest h.width h.todo).testBit (32*i+j) = true := by
    simp [rest,live,skip]
  have hw : i+1 < h.width := by
    by_cases last : i+1 < h.width
    · exact last
    · have eq : (h.width-1)*32 = 32*i := by omega
      have off := congrArg (fun x : Nat => x.testBit j) C.stop
      simp only [Nat.testBit_shiftRight,eq,Nat.zero_testBit,more] at off
      contradiction
  have saved : (previous h.width h.todo).testBit (32*(i+1)+j) = true := by
    unfold previous
    rw [Nat.testBit_and, Nat.testBit_shiftLeft,show 32*(i+1)+j-32 = 32*i+j by omega,more,
        decide_eq_true (by omega)]
    exact Bool.and_eq_true_iff.mpr ⟨inWidth hw j (by omega),rfl⟩
  have across : Blank (fresh h.width h.todo) (i+1) := by
    have high := nonzero_hit hw hj C.prevSafe saved
    intro k hk
    have re : (rep h.width).testBit (32*(i+1)+k) = true := inWidth hw k hk
    rw [fresh,Nat.testBit_xor,high k hk,re]
    rfl
  have bit := muxBit (n:=32*(i+1)+j) C.link
  rw [if_neg (by exact Bool.eq_false_iff.mp (across j (by omega))),saved] at bit
  exact ⟨hw,xorOK C.roots ▸ across,bit⟩

theorem firstSlot {i j : Nat} (anchor : Live p.mask i) (hj : j < 31)
    (allowed : (options31 t s h p).testBit (32*i+j) = true) :
    h.todo.testBit (32*i+j) = true := by
  have atHead : Live (fresh h.width h.todo) i := (xorOK C.roots).symm ▸ anchor
  have bit := muxBit (n:=32*i+j) C.link
  rw [if_pos (atHead j (by omega))] at bit
  exact bit.trans allowed

theorem choiceAppears {i j : Nat} (anchor : Live p.mask i) (hi : i < h.width) (hj : j < 31)
    (allowed : (options31 t s h p).testBit (32*i+j) = true) :
    ∃ k, i ≤ k ∧ k < h.width ∧ (chosen h.width h.todo).testBit (32*k+j) = true ∧
       ∀ z, i < z → z ≤ k → Blank p.mask z := by
  have start := C.firstSlot anchor hj allowed
  let chosenAt := fun u => (chosen h.width h.todo).testBit (32*u+j)
  -- Tails force the choice before the lane guard. The least index keeps
  -- us inside this sibling group even if a later group repeats the choice.
  suffices ∀ n u, h.width = u+n → u < h.width → h.todo.testBit (32*u+j) = true →
      ∃ k, u ≤ k ∧ k < h.width ∧ chosenAt k = true ∧
       ∀ z, u < z → z ≤ k → Blank p.mask z from
    this (h.width-i) i (by omega) hi start
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro u eq hu present
    cases use : chosenAt u with
    | true => exact ⟨u,Nat.le_refl _,hu,use,fun z l r => False.elim (by omega)⟩
    | false =>
      obtain ⟨hu',gap,there⟩ := C.nextSlot hu hj present use
      obtain ⟨k,le,lt,e,between⟩ := ih (u+1) (by omega) hu' there
      refine ⟨k,by omega,lt,e,fun z l r => ?_⟩
      by_cases ze : z = u+1
      · rwa [ze]
      · exact between z (by omega) r

theorem sameEdgeStep {i : Nat} (hi : i+1 < h.width) (blank : Blank p.mask (i+1)) :
    sameSlot h.b i h.b (i+1) ∧
    sameSlot (hole h.width h.code) i (hole h.width h.code) (i+1) ∧
    sameSlot (leftEnd31 t s h p) i (leftEnd31 t s h p) (i+1) := by
  have off : Blank (fresh h.width h.todo) (i+1) := (xorOK C.roots).symm ▸ blank
  have all (j : Nat) (hj : j < 32) :
      h.b.testBit (32*i+j) = h.b.testBit (32*(i+1)+j) ∧
      (hole h.width h.code).testBit (32*i+j) = (hole h.width h.code).testBit (32*(i+1)+j) ∧
      (leftEnd31 t s h p).testBit (32*i+j) = (leftEnd31 t s h p).testBit (32*(i+1)+j) := by
    have re : (rep h.width).testBit (32*(i+1)+j) = true := inWidth hi j hj
    have d := dupBitAux C.copies re (off j hj) (by omega)
    rw [show 32*(i+1)+j-32 = 32*i+j by omega] at d
    exact ⟨d.2.1,d.2.2,d.1⟩
  exact ⟨fun j h => (all j h).1,fun j h => (all j h).2.1,fun j h => (all j h).2.2⟩

end Controls

end T31.Search
