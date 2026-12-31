module
meta import T31Reader
public import T31.GeoInk

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

def triple {α : Type} (x y z u v : α) : Prop :=
  x=u ∧ y=v ∨ y=u ∧ z=v ∨ z=u ∧ x=v

variable {A : Hull27.Atlas} {t : Tables31} {σ : Chart} {i j a b l r c h : ℕ}
    {v : View} {x y z u w : Hull27.Label} {T : Target}
    {K : Hull27.Label → Hull27.Label → Prop}

theorem triAt (p : A.Pure) (e : A.edge x y) : A.Tri x y (A.turn x y) := by
  obtain ⟨z,f⟩ := p _ _ e
  rw [f.a.next]
  exact f

theorem turnTriple (q : A.Tri x y z) (m : triple x y z u w) :
    A.edge u w ∧ triple x y z w (A.turn u w) := by
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨q.a.edge,.inr (.inl ⟨rfl,q.a.next.symm⟩)⟩
  · exact ⟨q.b.edge,.inr (.inr ⟨rfl,q.b.next.symm⟩)⟩
  · exact ⟨q.c.edge,.inl ⟨rfl,q.c.next.symm⟩⟩

theorem noIsolated (p : A.Pure) (cov : Cov A K) (double : ∃ u v, K u v ∧ K v u)
    (q : A.Tri x y z) (xy : K x y) (yx : ¬K y x) (zy : ¬K z y) (xz : ¬K x z) : False := by
  let f (u w : Hull27.Label) : ℝ := if triple x y z u w then 1 else 0
  have move (u w : Hull27.Label) (e : K u w) : f u w = f w (A.turn u w) := by
    have d := triAt p (cov.edge _ _ e)
    have iff : triple x y z u w ↔ triple x y z w (A.turn u w) := by
      refine ⟨fun h => (turnTriple q h).2,fun h => ?_⟩
      have hh := (turnTriple q (turnTriple q h).2).2
      rw [d.b.next,d.c.next] at hh
      exact hh
    simp only [f,iff]
  have rev (u w) (e : K w u) : f u w=0 := by
    apply if_neg
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact yx e
    · exact zy e
    · exact xz e
  obtain ⟨i,j,ij,ji⟩ := double
  have eq := cov.join f move (fun u w uw wu => (rev u w wu).trans (rev w u uw).symm)
    x y i j xy ij
  rw [rev _ _ ji,show f x y = 1 from if_pos (.inl ⟨rfl,rfl⟩)] at eq
  exact one_ne_zero eq

theorem addCov (cov : Cov A K) (q : A.Tri x y z) (yx : K y x) :
    Cov A (fun u v => K u v ∨ triple x y z u v) := by
  refine ⟨fun u v e => e.elim (cov.edge u v) (fun h => (turnTriple q h).1),
    fun u v e => e.imp (cov.turn u v) (fun h => (turnTriple q h).2),?_⟩
  intro f turn across
  have old := cov.join f (fun u v h => turn u v (.inl h))
    (fun u v h k => across u v (.inl h) (.inl k))
  have a : f x y=f y z := by
    simpa only [q.a.next] using turn x y (.inr (.inl ⟨rfl,rfl⟩))
  have b : f y z=f z x := by
    simpa only [q.b.next] using turn y z (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  have eq := across x y (.inr (.inl ⟨rfl,rfl⟩)) (.inl yx)
  have anchor (u v) (e : K u v ∨ triple x y z u v) : f u v=f y x := by
    rcases e with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact old _ _ _ _ h yx
    · exact eq
    · exact a.symm.trans eq
    · exact (a.trans b).symm.trans eq
  exact fun u v i j e h => (anchor u v e).trans (anchor i j h).symm

def rim (v : View) (i j : ℕ) := v.dart j i ∧ ¬v.dart i j
def front (v : View) (a b c i j : ℕ) :=
  putDart v a b c j i ∧ ¬putDart v a b c i j

theorem inkAdded (σ : Chart) (ha : a<31) (hb : b<31) (hc : c<31) (v : View) :
    (fun x y => putDart v a b c (nm σ x) (nm σ y)) =
    fun x y => Ink v σ x y ∨ triple (pt σ a) (pt σ b) (pt σ c) x y := by
  have eq {j : ℕ} (hj : j<31) (x) : (j=nm σ x ↔ pt σ j=x) :=
    ⟨by rintro rfl; exact pt_nm σ x,by rintro rfl; exact (nm_pt σ hj).symm⟩
  funext x y
  simp only [putDart,Ink,triple,eq ha,eq hb,eq hc]

theorem turnTri {G : Ground A t} (R : Real (G.target σ) v)
    (base : v.dart b a) (e : c=(G.target σ).turn a b) :
    A.Tri (pt σ a) (pt σ b) (pt σ c) := by
  rw [e]
  change A.Tri _ _ (pt σ (nm σ _))
  rw [pt_nm]
  exact triAt G.pure (G.sphere.rev (R.edge base).2.2)

theorem coveredAdd {G : Ground A t} (m : Painted A v σ) (R : Real (G.target σ) v)
    (base : v.dart b a) (e : c=(G.target σ).turn a b) :
    Cov A (fun x y => putDart v a b c (nm σ x) (nm σ y)) := by
  have u := R.edge base
  have hc : c<31 := e.symm ▸ numLt σ (A.turn (pt σ a) (pt σ b))
  rw [inkAdded σ u.2.1 u.1 hc]
  exact addCov m.cov (turnTri R base e) (inkFrom σ R base)

theorem CoveredTriangle {G : Ground A t} (m : Painted A v σ) (R : Real (G.target σ) v)
    (base : rim v a b) (rb : rim v b l) (la : rim v l a) :
    (G.target σ).turn a b=l := by
  have e := (R.edge base.1)
  have hl := (R.edge rb.1).1
  rcases G.sphere.clique _ _ _ (G.sphere.rev e.2.2)
      (G.sphere.rev (R.edge rb.1).2.2) (G.sphere.rev (R.edge la.1).2.2) with q|q
  · change nm σ (A.turn _ _)=_
    rw [q.a.next,nm_pt _ hl]
  · exact (noIsolated G.pure m.cov m.joined q (inkFrom σ R rb.1)
      (fun p => rb.2 ((inkAt e.1 hl).mp p))
      (fun p => base.2 ((inkAt e.2.1 e.1).mp p))
      (fun p => la.2 ((inkAt hl e.2.1).mp p))).elim

end
end T31.Search.Surface
