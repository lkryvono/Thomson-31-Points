module
public import T31.Gate13
public import T31.Equate13

@[expose] public section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open T31 T31.Words T31.Sorted
namespace G16.Gate
noncomputable section

def Spec.debit (s : Spec) (f : ℕ) : Transfer := ⟨s.left f,s.right f,s.target f⟩
def Family.get (a : Family) (w : Witness) (i f k m n q : ℕ) : Sample :=
  let s := a.spec i
  let d := s.page (a.geom w) (w.row i)
  ⟨(s.debit f).apply d.concrete,q,q%162,Speed.field a.J 8 (q/162),Speed.field a.K 8 (q/162),k,m,n⟩
def Family.ok (a : Family) (w : Witness) :=
  ∀ i<a.count, ∀ f<a.width, ∀ k<(a.spec i).n, ∀ m<(a.spec i).m, ∀ n<(a.spec i).r, ∀ q<972,
    let t := a.get w i f k m n q
    Ready t (((a.spec i).debit f).atLine k q) = true ∧ Linked t

theorem Family.semantic {a : Family} (h : a.Passed) : ∃ w, a.ok w := by
  obtain ⟨w,p,g,l⟩ := h
  rw [Core.Roof.prepared_eq] at p
  rw [Core.Roof.chunk_eq] at g
  rw [Family.pay,G16.every_eq] at l
  refine ⟨w,?_⟩
  intro i hi f hf k hk m hm n hn q hq
  have b := T31.Lanes.all_true l i hi
  simp only [Spec.pass,Bool.and_eq_true,G16.ready_eq,G16.every_eq] at b
  let d := ((a.spec i).page (a.geom w) (w.row i)).concrete
  let z := (a.spec i).debit f
  have x : _root_.Speed.G.narrow (6*d.n) d.X = true := b.1.1
  have y : z.gate d = true := T31.Lanes.all_true b.2 f hf
  have t := z.key x y (k:=k) (q:=q) hk hq
  have u : (z.apply d).passes = true := Transfer.raw b.1.2
  constructor
  · simp only [Ready,Bool.and_eq_true,Nat.blt_eq]
    exact ⟨⟨⟨u,hq⟩,t⟩,⟨hk,hm⟩,hn⟩
  · exact (a.roof w).concrete.linked p g hq rfl rfl rfl rfl

theorem Family.fromList {a : Family} {w : Witness} (h : a.ok w)
    (xs : List ℕ) (i f k m n price : ℕ) (hi : i<a.count) (hf : f<a.width)
    (hk : k<(a.spec i).n) (hm : m<(a.spec i).m) (hn : n<(a.spec i).r)
    (key : ∀ q ∈ xs, q<972 ∧ ((a.spec i).debit f).atLine k q = price) :
    Complete (xs.map (a.get w i f k m n)) price := by
  constructor
  · apply List.all_eq_true.mpr
    intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    rw [← (key q hq).2]
    exact (h i hi f hf k hk m hm n hn q (key q hq).1).1
  · intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact (h i hi f hf k hk m hm n hn q (key q hq).1).2
end
end G16.Gate

-- The local theorem audit includes private lemmas.
