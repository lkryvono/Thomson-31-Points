module
meta import T31Reader
public import T31.StarCenter

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

variable {a : Job} {k i j g c x l z : Nat} {T : Target} {v : View} {row : Row}
namespace Sound
variable (C : Sound a)
include C
theorem guardAt (hi : i<a.w) (h : j<8) (on : j<lane a.h i) (hz : z<32) :
    (bit (cut (a.curr j) a.nv) i z=false ∧ bit (a.curr j &&& a.seen j) i z=false) ∧
    bit (flip a.w (nz a.w (a.curr j))) i z=false ∧ bit (many a.w (a.curr j)) i z=false := by
  let r := cut (a.curr j) a.nv ||| (a.curr j &&& a.seen j) |||
        flip a.w (nz a.w (a.curr j)) ||| many a.w (a.curr j)
  have no : bit (a.go j &&& r) i z=false := by
    change bit (a.guard j) i z=false
    rw [C.step j h,bit,Nat.zero_testBit]
  have yes := (C.goAt hi hz (Nat.le_of_lt h)).trans (decide_eq_true on)
  have off : bit r i z=false := Bool.eq_false_iff.mpr (fun e =>
    Bool.false_ne_true (no.symm.trans ((andBit _ _ _ _).mpr ⟨yes,e⟩)))
  unfold r at off
  rw [unsetOr,unsetOr,unsetOr] at off
  exact ⟨off.1.1,off.1.2,off.2⟩

theorem corner (hi : i<a.w) (h : j<8) (on : j<lane a.h i) :
    ∃ z, z<31 ∧ Point (a.curr j) i z := by
  have p := C.guardAt hi h on (by decide : 0<32)
  exact singlePoint hi (C.currSmall _) p.2.2 p.2.1
theorem marked (hi : i<a.w) (h : j≤8) (hz : z<32) :
    bit (a.seen j) i z=true ↔ ∃ u, u<j ∧ u<lane a.h i ∧ bit (a.curr u) i z=true := by
  induction j with
  | zero => simp [Job.seen,bit]
  | succ j ih =>
    rw [Job.seenStep,orBit,andBit,ih (by omega),C.goAt hi hz (by omega),decide_eq_true_eq]
    constructor
    · rintro (⟨u,lt,b⟩|b)
      · exact ⟨u,by omega,b⟩
      · exact ⟨j,by omega,b⟩
    · rintro ⟨u,lt,b⟩
      by_cases q : u=j
      · exact .inr (q ▸ b)
      exact .inl ⟨u,by omega,b⟩
end Sound

structure Trail (T : Target) (c : Nat) (u : Nat → Nat) : Prop where
  bound : ∀ j, j<T.deg c → u j<31
  distinct : ∀ j k, j<k → k<T.deg c → u j ≠ u k
  rim : ∀ z, z<31 → (T.adj c z ↔ ∃ j, j<T.deg c ∧ z=u j)
  consecutive : ∀ j, j+1<T.deg c → T.adj (u j) (u (j+1))

theorem subLeft {m n o : Nat} (q : cut x (cut (m &&& n) o)=0) (hit : bit x i z=true) :
    bit m i z=true := by
  by_cases h : bit m i z=true
  · exact h
  have off : bit (cut (m &&& n) o) i z=false := by
    rw [Bool.eq_false_iff,Ne,cutBit,andBit]
    exact fun p => h p.1.1
  have wrong := (cutBit _ _ _ _).mpr ⟨hit,off⟩
  rw [q,bit,Nat.zero_testBit] at wrong
  contradiction

namespace Reads
variable (p : Reads a i T v row) (e : Entry a k i c)
include p e
omit e in
theorem stepPair {u : Nat → Nat}
    (bounded : ∀ j, j<T.deg c → u j<31)
    (points : ∀ j, j<T.deg c → Point (a.curr j) i (u j))
    (h : j+1<T.deg c) : T.adj (u j) (u (j+1)) := by
  have lo : j<T.deg c := by omega
  have lt := bounded _ h
  have one := (points _ h _ (by omega)).mpr rfl
  have m : bit (a.nbr (a.curr j)) i (u (j+1))=true := by
    cases j with
    | zero =>
      exact subLeft (x:=a.x.second) (m:=a.nbr a.x.first) (n:=a.nv) (o:=0) p.ok.pair one
    | succ j =>
      rw [Job.curr,cutBit,andBit] at one
      exact one.1.1
  exact p.proper.real.adj ((p.readNbr (bounded _ lo) (points _ lo) lt).mp m)

theorem path :
    ∃ u, Trail T c u ∧ ∀ j, j<T.deg c → Point (a.curr j) i (u j) := by
  have bound := (T.degrees _ e.lt).2
  have ht := (p.heightEq e).2
  have choose (j : Nat) : ∃ z, j<T.deg c → z<31 ∧ Point (a.curr j) i z := by
    by_cases q : j<T.deg c
    · obtain ⟨z,l,m⟩ := p.ok.corner p.width (j:=j) (by omega) (by omega)
      exact ⟨z,fun _ => ⟨l,m⟩⟩
    exact ⟨0,fun h => False.elim (q h)⟩
  let u := fun j => Classical.choose (choose j)
  have lu (j) (hj : j<T.deg c) : u j<31 := (Classical.choose_spec (choose j) hj).1
  have pt (j) (hj : j<T.deg c) : Point (a.curr j) i (u j) :=
    (Classical.choose_spec (choose j) hj).2
  refine ⟨u,⟨lu,?_,?_,fun _ => p.stepPair lu pt⟩,pt⟩
  · intro j l jl hl eq
    have lj := lu l hl
    have mark := p.ok.guardAt p.width (show l<8 by omega) (by omega) (show u l<32 by omega)
    have early : bit (a.seen l) i (u l)=true :=
      (p.ok.marked p.width (by omega) (by omega)).mpr
        ⟨j,jl,by omega,(pt _ (by omega) _ (by omega)).mpr eq⟩
    exact Bool.false_ne_true (mark.1.2.symm.trans
      ((andBit _ _ _ _).mpr ⟨(pt _ hl _ (by omega)).mpr rfl,early⟩))
  · intro z hz
    rw [←p.allEdges e hz,p.ok.done,p.ok.marked p.width (by decide) (by omega),ht]
    constructor
    · rintro ⟨j,_,hj,hit⟩
      exact ⟨j,hj,((pt j hj z (by omega)).mp hit).symm⟩
    · rintro ⟨j,hj,d⟩
      exact ⟨j,by omega,hj,(pt _ hj _ (by omega)).mpr d.symm⟩
end Reads
end
end T31.Search.Packed.Star
