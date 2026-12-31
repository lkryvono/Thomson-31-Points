module
public import T31.GlobalContract
public import T31.Mask

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace T31.Hull27
abbrev Label := Vertex
structure Atlas where
  edge : Label → Label → Prop
  turn : Label → Label → Label

namespace Atlas
variable {A : Atlas} {x u y v z a b : Label}

def nbr (A : Atlas) (x : Label) := univ.filter (A.edge x)

@[simp] theorem mem_nbr : u ∈ A.nbr x ↔ A.edge x u := by simp [nbr]

structure Arc (A : Atlas) (x u y : Label) : Prop where
  edge : A.edge x u
  next : A.turn x u = y

structure Tri (A : Atlas) (x u y : Label) : Prop where
  a : A.Arc x u y
  b : A.Arc u y x
  c : A.Arc y x u

structure Box (A : Atlas) (x u y v : Label) : Prop where
  a : A.Arc x u y
  b : A.Arc u y v
  c : A.Arc y v x
  d : A.Arc v x u

theorem Tri.rot (t : A.Tri x u y) : A.Tri u y x := ⟨t.b,t.c,t.a⟩
theorem Box.rot (q : A.Box x u y v) : A.Box u y v x := ⟨q.b,q.c,q.d,q.a⟩

def LocalCycle (A : Atlas) : Prop :=
  ∀ u (P : Label → Prop), (∀ x, A.edge x u → P x → P (A.turn x u)) →
    ∀ x, A.edge x u → P x → ∀ y, A.edge y u → P y

def Short (A : Atlas) : Prop :=
  ∀ x u, A.edge x u → (∃ y, A.Tri x u y) ∨ (∃ y v, A.Box x u y v)

def Full (A : Atlas) : Prop :=
  ∀ x u y, A.edge x u → A.edge u y → A.edge y x → A.Tri x u y ∨ A.Tri y u x

structure Regular (A : Atlas) : Prop where
  rev : ∀ {i j}, A.edge i j → A.edge j i
  ne : ∀ {i j}, A.edge i j → i ≠ j
  degree : ∀ i, 4 ≤ (A.nbr i).card
  cycle : A.LocalCycle
  short : A.Short
  clique : A.Full

abbrev Route := List (Label × Label)

def hit (x u : Label) : ℝ := if x = u then 1 else 0

def flux (L : Route) (i : Label) :=
  (L.map fun e => hit e.1 i - hit e.2 i).sum

def mark (x u a b : Label) : ℝ :=
  hit x a * hit u b - hit x b * hit u a

def wind (L : Route) (a b : Label) :=
  (L.map fun e => mark e.1 e.2 a b).sum

def Fits (A : Atlas) (L : Route) : Prop := ∀ e ∈ L, A.edge e.1 e.2

def Fills (A : Atlas) : Prop :=
  ∀ L : Route, A.Fits L → (∀ i, flux L i = 0) →
    ∃ p : Label → Label → ℝ, ∀ a b, A.edge a b →
      p a b = p b (A.turn a b) ∧ p a b - p b a = wind L a b

structure Sphere (A : Atlas) : Prop extends A.Regular where
  fill : A.Fills

theorem Regular.pre (h : A.Regular) (e : A.edge u y) : ∃ x, A.Arc x u y := by
  rcases h.short _ _ e with ⟨x,t⟩|⟨v,x,q⟩
  · exact ⟨_,t.c⟩
  · exact ⟨_,q.d⟩

theorem Regular.post (h : A.Regular) (e : A.edge x u) : A.edge u (A.turn x u) := by
  rcases h.short _ _ e with ⟨y,t⟩ | ⟨y,v,q⟩
  · rw [t.a.next]; exact t.b.edge
  · rw [q.a.next]; exact q.b.edge

theorem Regular.inj (h : A.Regular) (e : A.edge x u) (f : A.edge y u)
    (he : A.turn x u = A.turn y u) : x = y := by
  let g : {i // A.edge i u} → {i // A.edge i u} := fun i => ⟨A.turn i u,h.rev (h.post i.2)⟩
  have surj : Function.Surjective g := by
    rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩ := h.pre (h.rev hj)
    exact ⟨⟨i,hi.edge⟩,Subtype.ext hi.next⟩
  have hin := (Finite.injective_iff_surjective (f:=g)).mpr surj
  exact congrArg Subtype.val (hin (a₁ := ⟨x,e⟩) (a₂ := ⟨y,f⟩) (Subtype.ext he))

theorem Regular.no_small (h : A.Regular) (u : Label) (s : Finset Label)
    (hs : s.card ≤ 3) (hx : x ∈ s) (he : A.edge x u)
    (closed : ∀ i ∈ s, A.turn i u ∈ s) : False :=
  have sub : A.nbr u ⊆ s := fun j hj => h.cycle u (· ∈ s)
    (fun _ _ hi => closed _ hi) x he hx j (h.rev (mem_nbr.mp hj))
  have hle := (h.degree u).trans ((card_le_card sub).trans hs)
  by omega

theorem Regular.back (h : A.Regular) (e : A.edge x u) : A.turn x u ≠ x :=
  fun he => h.no_small u {x} (by simp) (by simp) e
    (fun i hi => by simp only [mem_singleton] at hi ⊢; rw [hi,he])

theorem Arc.not_rev (e : A.Arc x u y) (h : A.Regular) (r : A.Arc y u x) : False :=
  h.no_small u {x,y} ((card_insert_le _ _).trans (by simp)) (by simp) e.edge (by
    intro i hi
    simp at hi
    rcases hi with rfl|rfl <;> simp [e.next,r.next])

def Pure (A : Atlas) : Prop := ∀ x u, A.edge x u → ∃ y, A.Tri x u y
theorem trace_at (h : A.Regular) (p : Label → Label → ℝ)
    (turn : ∀ i j, A.edge i j → p i j = p j (A.turn i j))
    (w : Label) (s : Label → ℝ)
    (jump : ∀ i, A.edge i w → p w i - p i w = s i - s (A.turn i w))
    (hwx : A.edge w x) (hwy : A.edge w y) : p w x - s x = p w y - s y := by
  refine h.cycle w (fun i => p w x - s x = p w i - s i) ?_ x (h.rev hwx) rfl y (h.rev hwy)
  intro i hi e
  linarith [jump i hi, turn i w hi]

end Atlas
def relation (T : Atlas) : AdjTable := fun i j => decide (T.edge i j)
@[simp] theorem relation_hood (T : Atlas) (i) : hood (relation T) i = T.nbr i := by
  ext j; simp [relation]

@[simp] theorem relation_edge {T : Atlas} {i j} : relation T i j = true ↔ T.edge i j :=
  decide_eq_true_iff

theorem relation_support {T : Atlas} (h : T.Regular) : support (relation T) = univ := by
  refine eq_univ_of_forall (fun i => mem_support.mpr ?_)
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (h.degree i))
  exact ⟨j,relation_edge.mpr (Atlas.mem_nbr.mp hj)⟩

end T31.Hull27

-- The local theorem audit includes private lemmas.
