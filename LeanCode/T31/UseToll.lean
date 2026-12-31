module
public import T31.Toll13
public import T31.UsePane

@[expose] public section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open T31 T31.Words T31.Sorted Speed CAP T31.Lanes
namespace G16.Toll
noncomputable section

def Mat.cost (a : Mat) (p q h : ℕ) := G.get (a.T p q) (6*h)
def Debit.fee1 (w : Debit) (q h : ℕ) := G.get (w.Q q) (6*h)
def Debit.fee2 (w : Debit) (p h : ℕ) := G.get (w.P p) (6*h)
theorem bound {a : Mat} {w : Debit} (m : a.narrow = true) (d : w.pay a = true)
    {p q h : ℕ} (u : p<a.d) (v : q<a.d) (r : h<a.length) :
    a.cost p q h + w.fee1 q h + w.fee2 p h ≤ G.get w.X (6*h)+G.H2 := by
  have val (x : ℕ) (f : ℕ → Bool) : Core.Roof.value x f = f x := by cases x <;> rfl
  simp only [Debit.pay,Debit.ready,Debit.charge,val,Mat.narrow,Bool.and_eq_true,G16.every_eq] at m d
  have tc := small_of (all_true (all_true m p u) q v)
  have f1 := small_of ((Bool.and_eq_true _ _).mp (all_true d.1.2 q v)).2
  have f2 := small_of ((Bool.and_eq_true _ _).mp (all_true d.1.2 p u)).1
  have x := small_of d.1.1
  have e := all_true (all_true d.2 p u) q v
  have l : w.X+G.H2*G.ones (6*a.length) =
      packSum 96 (6*a.length) (fun i => G.get w.X i+G.H2) := by
    rw [packSum_add,← rep x.1,scalar']
  have b : a.T p q + w.P p + w.Q q =
      packSum 96 (6*a.length) (fun i => G.get (a.T p q) i + G.get (w.P p) i + G.get (w.Q q) i) := by
    rw [packSum_add,packSum_add,← rep tc.1,← rep f2.1,← rep f1.1]
  have z := all_le l b (fun i hi => by have := x.2 i hi; unfold G.H2;omega)
    (fun i hi => by have := tc.2 i hi;have := f1.2 i hi;have := f2.2 i hi; omega)
    e (6*h) (by omega)
  unfold Mat.cost Debit.fee1 Debit.fee2
  rwa [add_right_comm] at z

theorem grab {f : Pane.Frame} {c : Pane.Colour} {k y : ℕ} (h : k<c.n) (w : y<6) :
    G.get (block (f.bet c) k) y =
      G.get (f.bill >>> (96*y)) (6*(c.start+k)) := by
  change slot 96 (slot (96*6) (slot (576*c.n) (f.bill >>> (576*c.start)) 0) k) y = _
  rw [inner _ _ _ _ _ w]
  change slot 96 (slot (576*c.n) (f.bill >>> (576*c.start)) 0) (6*k+y) =
    slot 96 (f.bill >>> (96*y)) (6*(c.start+k))
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [slot_bit,Nat.testBit_shiftRight]
  by_cases e : i<96
  · have t : 96*(6*k+y)+i < 576*c.n := by omega
    simp only [e,t,decide_true,Bool.true_and,Nat.mul_zero,Nat.zero_add]
    congr 1
    omega
  · simp [e]

def Debit.set (w : Debit) (p q h : ℕ) (d : Page) : Page :=
  {d with S := w.fee1 q h * G.ones 6,T := w.fee2 p h * G.ones 6}
def Debit.entry (w : Debit) (p q h : ℕ) (f : Pane.Frame) (g : Pane.Sheet)
    (t : Pane.Inputs) (i k m n u : ℕ) : Sample :=
  let v := f.get g.grid.n u
  let d := ((f.spec (g.colour i)).page (f.geo g) (f.line g t i)).concrete
  ⟨w.set p q h d,u,v.a,v.b,v.c,k,m,n⟩
theorem constant (v i : ℕ) (u : i<6) (h : v<2^96) : G.get (v*G.ones 6) i = v := by
  rw [scalar']
  exact slot_packSum 96 6 (fun _ => v) (fun _ _ => h) i u

theorem key {a : Mat} {w : Debit} (m : a.narrow = true) (d : w.pay a = true)
    {p q : ℕ} (u : p<a.d) (v : q<a.d)
    {f : Pane.Frame} {s : Pane.Sheet} {c : Pane.Colour} {k i : ℕ}
    (j : k<c.n) (e : i<972) (r : c.start+k<a.length)
    (x : w.X = f.bill >>> (96*(5-i/162))) (L R : ℕ) :
    let b := ((f.spec c).page (f.geo s) ⟨L,R,f.bet c⟩).concrete
    (w.set p q (c.start+k) b).key k i (a.cost p q (c.start+k)) = true := by
  have y := bound m d u v r
  have z : i/162<6 := by omega
  rw [x,← grab (f:=f) j (by omega : 5-i/162 < 6)] at y
  let g := w.set p q (c.start+k)
  let b := ((f.spec c).page (f.geo s) ⟨L,R,f.bet c⟩).concrete
  change (g b).key k i (a.cost p q (c.start+k)) = true
  simp only [g,Debit.set,Page.key,Nat.ble_eq]
  rw [constant (w.fee1 q (c.start+k)) (i/162) (by omega) (slot_lt _ _ _),
    constant (w.fee2 p (c.start+k)) (i/162) (by omega) (slot_lt _ _ _)]
  exact y

theorem accept {s : Box.Store} {b : ℕ} {f : Pane.Frame} {g : Pane.Sheet}
    (t : Box.Good g.grid s 0 b) (test : f.scan s g.grid.n b 0 972 = true)
    (paid : f.Paid g) :
    ∃ h, ∀ i<g.length, ∀ k<(g.colour i).n, ∀ m<(g.colour i).m, ∀ n<(g.colour i).r,
      ∀ u<972, f.loc u ≠ 4294967295 →
      ∀ (a : Mat) (w : Debit), a.narrow = true → w.pay a = true →
      ∀ p<a.d, ∀ q<a.d, (g.colour i).start+k < a.length →
      w.X = f.bill >>> (96*(5-u/162)) →
      let j := (g.colour i).start+k
      let z := w.entry p q j f g h i k m n u
      Ready z (a.cost p q j) = true ∧ Linked z := by
  obtain ⟨h,hh⟩ := paid
  rw [Pane.Frame.check,G16.every_eq] at hh
  refine ⟨h,?_⟩
  intro i hi k hk m hm n hn u hu act a w ma ew p hp q hq len eq
  have ok := T31.Lanes.all_true hh i hi
  simp only [Bool.and_eq_true,G16.ready_eq] at ok
  let c := g.colour i
  let j := c.start+k
  let y := (f.line g h i)
  let d := ((f.spec c).page (f.geo g) y).concrete
  have e : (w.set p q j d).passes = true := Transfer.raw ok.2
  have l := key (s:=g) ma ew hp hq hk hu len eq y.L y.R
  constructor
  · simp only [Ready,Bool.and_eq_true,Nat.blt_eq]
    exact ⟨⟨⟨e,hu⟩,l⟩,⟨hk,hm⟩,hn⟩
  · exact Pane.Frame.holds t test hu act
end
end G16.Toll

-- The local theorem audit includes private lemmas.
