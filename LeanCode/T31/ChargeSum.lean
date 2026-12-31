module
public import T31.Charge

@[expose] public section

/-! P9. Match only edges with positive total charge to distinct nonedges.
The signs and cardinality of all other preimages are immaterial. -/
namespace T31.Face
open Finset CaseGeometry
noncomputable section
set_option maxHeartbeats 600000
abbrev Pair := Label × Label
abbrev Pairs := Faceted.pairs

theorem pair_mem (e : Pair) : e ∈ Pairs ↔ e.1 < e.2 := by simp [Pairs,Faceted.pairs]

variable {Y : Config} (A : Faceted Y)
def nonedges := Pairs \ A.edges

theorem edge_mem (e : Pair) : e ∈ A.edges ↔ e.1 < e.2 ∧ A.Edge e.1 e.2 := by
  simp [Faceted.edges,Faceted.pairs,Faceted.Edge]

theorem nonedge_mem (e : Pair) : e ∈ nonedges A ↔ e.1 < e.2 ∧ ¬ A.Edge e.1 e.2 := by
  rw [nonedges,mem_sdiff,pair_mem,edge_mem]
  tauto

/-- The only geometric inputs to the one-hull inequality. -/
structure Geometry : Prop where
  admiss : admissible Y
  cap : Cap Y 0.845
  sep : Separated Y
  facial : faces A.mask ⊆ A.tiles
  short : ∀ i j, A.Edge i j → chord Y i j < 1.0623
  contact : ∀ i j, i ≠ j → chord Y i j ≤ 0.853 → A.Edge i j

theorem nonedge_range (g : Geometry A) {e : Pair} (he : e ∈ nonedges A) :
    C ≤ chord Y e.1 e.2 ∧ chord Y e.1 e.2 ≤ 2 := by
  obtain ⟨ij,hn⟩ := (nonedge_mem A e).mp he
  have above := lt_of_not_ge (fun h => hn (g.contact _ _ ij.ne h))
  refine ⟨by unfold C;linarith,?_⟩
  apply (norm_sub_le _ _).trans
  rw [g.admiss.2,g.admiss.2]
  norm_num

def Incident (e f : Pair) : Prop :=
  {e.1,e.2,f.1} ∈ A.tiles ∧ {e.1,e.2,f.2} ∈ A.tiles ∧ A.common e.1 e.2 = {f.1,f.2}

theorem opposite (g : Geometry A) {e : Pair} (he : e ∈ A.edges) :
    ∃ f ∈ nonedges A, Incident A e f := by
  have adj := ((edge_mem A e).mp he).2
  have hh : (A.common e.1 e.2).card = 2 :=
    A.two_incident g.admiss (by norm_num) g.cap g.facial _ _ adj
  have ex : ∃ k l, k < l ∧ A.common e.1 e.2 = {k,l} := by
    obtain ⟨k,l,ne,h⟩ := card_eq_two.mp hh
    rcases lt_or_gt_of_ne ne with a|a
    · exact ⟨k,l,a,h⟩
    · exact ⟨l,k,a,h.trans (pair_comm _ _)⟩
  obtain ⟨k,l,kl,h⟩ := ex
  have tile (v : Label) (hv : v ∈ A.common e.1 e.2) :=
    g.facial (triangle_in_faces A.mask_sym ((A.incident_labels ..).mp hv))
  have a := tile k (by rw [h];simp)
  have b := tile l (by rw [h];simp)
  exact ⟨(k,l),(nonedge_mem A _).mpr ⟨kl,opposite_nonedge g.admiss g.cap A g.facial kl.ne a b⟩,
    a,b,h⟩

theorem matched {U V : Finset Pair} {a b : Pair → ℝ} (hb : ∀ y ∈ V, 0 ≤ b y)
    (R : Pair → Pair → Prop)
    (ex : ∀ x ∈ U, 0 < a x → ∃ y ∈ V, R x y ∧ a x ≤ b y)
    (uniq : ∀ x ∈ U, ∀ z ∈ U, ∀ y ∈ V, R x y → R z y → x = z) :
    ∑ x ∈ U, a x ≤ ∑ y ∈ V, b y := by
  classical
  let S := U.filter (fun x => 0 < a x)
  have sub : S ⊆ U := filter_subset _ _
  have chooseY : ∀ x ∈ S, ∃ y ∈ V, R x y ∧ a x ≤ b y :=
    fun x hx => ex x (sub hx) (mem_filter.mp hx).2
  choose! f hf hr hw using chooseY
  have inject : Set.InjOn f (↑S : Set Pair) := by
    intro x hx z hz eq
    exact uniq x (sub hx) z (sub hz) (f x) (hf x hx) (hr x hx) (eq.symm ▸ hr z hz)
  have img : S.image f ⊆ V := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hf _ hx
  have h0 : ∑ x ∈ U \ S, a x ≤ 0 := sum_nonpos fun x hx => by
    obtain ⟨xu,xn⟩ := mem_sdiff.mp hx
    exact le_of_not_gt (fun e => xn (mem_filter.mpr ⟨xu,e⟩))
  calc
    _ ≤ ∑ x ∈ S, a x := by rw [← sum_sdiff sub];linarith
    _ ≤ ∑ x ∈ S, b (f x) := sum_le_sum hw
    _ = ∑ y ∈ S.image f, b y := (sum_image inject).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg img (fun y hy _ => hb y hy)

def positiveTarget (e f : Pair) : Prop :=
  Incident A e f ∧ Eligible (chord Y e.1 e.2 ^ 2) (legs Y e.1 e.2 f.1 f.2)

theorem target_unique (g : Geometry A) (e : Pair) (he : e ∈ A.edges)
    (e' : Pair) (he' : e' ∈ A.edges) (f : Pair) (hf : f ∈ nonedges A)
    (h : positiveTarget A e f) (h' : positiveTarget A e' f) : e = e' := by
  have eq := eligible_unique g.admiss g.cap g.sep A ((nonedge_mem A _).mp hf).1.ne
    h.1.1 h.1.2.1 h'.1.1 h'.1.2.1 h.2 h'.2
  have a := ((edge_mem A _).mp he).1
  have b := ((edge_mem A _).mp he').1
  have p : e.1 ∈ ({e'.1,e'.2}:Finset Label) := eq ▸ mem_insert_self _ _
  have q : e.2 ∈ ({e'.1,e'.2}:Finset Label) := eq ▸ by simp
  simp only [mem_insert,mem_singleton] at p q
  rcases p with p|p <;> rcases q with q|q
  · exact (a.ne (p.trans q.symm)).elim
  · exact Prod.ext p q
  · exact (lt_asymm a (p.symm ▸ q.symm ▸ b)).elim
  · exact (a.ne (p.trans q.symm)).elim

namespace Price
variable (p : Price)
def residual (Y : Config) (e : Pair) := p.rem (chord Y e.1 e.2)
def sidePart (Y : Config) (e : Pair) (k : Label) :=
  p.part (chord Y e.1 e.2) (chord Y e.1 k) (chord Y e.2 k)
def edgeTotal (e : Pair) := ∑ k ∈ A.common e.1 e.2, p.sidePart Y e k
def extra (e : Pair) := p.edgeTotal A e - p.residual Y e

theorem local_charge (g : Geometry A) (hp : p.Valid) {e f : Pair}
    (he : e ∈ A.edges) (hf : f ∈ nonedges A) (inc : Incident A e f) :
    p.extra A e ≤ p.residual Y f ∧ (0 < p.extra A e → positiveTarget A e f) := by
  obtain ⟨hs,hv⟩ := nonedge_range A g hf
  have kl := ((nonedge_mem A f).mp hf).1.ne
  have hupper := g.short _ _ ((edge_mem A e).mp he).2
  have ht := (turn_sign g.admiss g.cap A kl inc.1 inc.2.1).1
  have h := p.charge_le hp (norm_nonneg _) hupper hs hv (quadrilateral ..)
    (free_lambda g.admiss.2 _ _ _ _ _) ht
  unfold extra edgeTotal sidePart residual
  rw [inc.2.2,sum_pair kl,p.parts,add_sub_cancel_left]
  exact ⟨h.1,fun v => ⟨inc,h.2 v⟩⟩

theorem total_charge (g : Geometry A) (hp : p.Valid) :
    ∑ e ∈ A.edges, p.extra A e ≤ ∑ f ∈ nonedges A, p.residual Y f := by
  apply matched _ (positiveTarget A) _ (target_unique A g)
  · intro f hf
    obtain ⟨a,b⟩ := nonedge_range A g hf
    exact (hp.residual _ a b).1
  · intro e he h
    obtain ⟨f,hf,inc⟩ := opposite A g he
    have q := p.local_charge A g hp he hf inc
    exact ⟨f,hf,q.2 h,q.1⟩

end Price
end
end T31.Face

-- The local theorem audit includes private lemmas.
