module
meta import T31Reader
public import T31.GeoChart

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

def Ink (v : View) (σ : Chart) (x y : Hull27.Label) :=
  v.dart (nm σ x) (nm σ y)
def Visible (v : View) := ∀ j, j<v.n ↔ ∃ k, v.adj j k
def Counted (v : View) := ∀ j, j<v.n → Card (v.adj j) (v.drawn j)
structure Painted (A : Hull27.Atlas) (v : View) (σ : Chart) : Prop where
  cov : Cov A (Ink v σ)
  joined : ∃ x y, Ink v σ x y ∧ Ink v σ y x
  visible : Visible v
  counted : Counted v

variable {A : Hull27.Atlas} {t : Tables31} {σ ρ : Chart} {i j k n : ℕ}
    {v : View} {x y z u : Hull27.Label} {T : Target}

theorem inkAt (hi : i<31) (hj : j<31) : Ink v σ (pt σ i) (pt σ j) ↔ v.dart i j := by
  rw [Ink,nm_pt _ hi,nm_pt _ hj]

theorem inkFrom (σ : Chart) (R : Real T v) (d : v.dart i j) :
    Ink v σ (pt σ i) (pt σ j) :=
  (inkAt (lt_of_lt_of_le (R.dom d).1 R.size) (lt_of_lt_of_le (R.dom d).2 R.size)).mpr d

theorem Aligned.names (p : Aligned σ ρ n) (h : nm σ x<n) : nm ρ x=nm σ x := by
  have e := p _ h
  rw [pt_nm] at e
  exact pt_inj (σ:=ρ) (numLt _ _) (numLt _ _) ((pt_nm ρ x).trans e)

theorem Aligned.symm (p : Aligned σ ρ n) : Aligned ρ σ n := fun i h => (p i h).symm

theorem Aligned.ink (p : Aligned σ ρ v.n) (r : Real T v) :
    Ink v σ = Ink v ρ := by
  have step {α β : Chart} (q : Aligned α β v.n) (x y : Hull27.Label)
      (e : Ink v α x y) : Ink v β x y := by
    obtain ⟨a,b⟩ := r.dom e
    unfold Ink
    rw [q.names a,q.names b]
    exact e
  funext x y
  exact propext ⟨step p _ _,step p.symm _ _⟩

theorem Painted.align (u : Painted A v σ) (p : Aligned σ ρ v.n) (r : Real T v) :
    Painted A v ρ := by
  have e := p.ink r
  exact ⟨e ▸ u.cov,e ▸ u.joined,u.visible,u.counted⟩

theorem properOf (G : Ground A t) (σ : Chart) (visible : Visible v) (counted : Counted v)
    (n : v.n≤31) (edge : ∀ {i j}, v.dart i j → A.edge (pt σ i) (pt σ j))
    (trust : Trusted (G.target σ) v.lab v.n)
    (pending : ∀ j, j<31 → (v.n≤j ∨ v.lab j=0) → v.free ((G.target σ).deg j))
    (bound : ∀ i, i<v.n → (G.target σ).deg i≤v.cap i)
    (two : ∀ i, i<v.n → 2≤v.drawn i) : Proper (G.target σ) t v := by
  have dom {i j} (q : v.dart i j) : i<v.n ∧ j<v.n :=
    ⟨(visible _).mpr ⟨j,.inl q⟩,(visible _).mpr ⟨i,.inr q⟩⟩
  have drawn {i j} (q : v.dart i j) : (G.target σ).adj i j :=
    ⟨lt_of_lt_of_le (dom q).1 n,lt_of_lt_of_le (dom q).2 n,edge q⟩
  have sub (j k : ℕ) (e : v.adj j k) : (G.target σ).adj j k :=
    e.elim (fun h => drawn h) (fun h => (G.target σ).sym (drawn h))
  have card (j) (hj : j<v.n) := G.exactTarget σ j (lt_of_lt_of_le hj n)
  exact ⟨⟨n,dom,drawn,fun _ e => (trust _ e).2,fun hj => pending _ hj,
    fun {i} hi => ⟨(counted i hi).le (card i hi) (sub i),bound i hi⟩,
    fun {i _} hi => (counted i hi).missing1 (card i hi) (sub i),
    fun {i _ _} hi => (counted i hi).missing2 (card i hi) (sub i)⟩,
    fun _ e => (trust _ e).1,G.quotas σ,G.irref σ,two⟩

theorem alignProper {G : Ground A t} (q : Painted A v σ) (p : Aligned σ ρ v.n)
    (R : Proper (G.target σ) t v) : Proper (G.target ρ) t v := by
  have dg (j) (hj : j<v.n) : (G.target ρ).deg j=(G.target σ).deg j :=
    congrArg (fun u => (A.nbr u).card) (p j hj).symm
  apply properOf G ρ q.visible q.counted R.real.size _ _ _ _ R.minimum
  · intro j k e
    rw [←p j (R.real.dom e).1,←p k (R.real.dom e).2]
    exact (R.real.edge e).2.2
  · intro j nz
    have old := R.occ j nz
    exact ⟨old,(R.real.exactLab old nz).trans (dg j old).symm⟩
  · intro j hj un
    by_cases old : j<v.n
    · rw [dg j old]
      exact R.real.openLab hj un
    let k := nm σ (pt ρ j)
    have fresh : v.n≤k := by
      by_contra! h
      have e : nm ρ (pt ρ j)=k := p.names h
      rw [nm_pt ρ hj] at e
      exact old (e ▸ h)
    have e : (G.target ρ).deg j=(G.target σ).deg k := by
      change (A.nbr _).card=(A.nbr (pt σ (nm σ _))).card
      rw [pt_nm]
    rw [e]
    exact R.real.openLab (numLt _ _) (.inl fresh)
  · intro j hj
    rw [dg _ hj]
    exact (R.real.bounded hj).2

theorem Cov.out {K : Hull27.Label → Hull27.Label → Prop} (p : A.Pure) (m : Cov A K)
    (e : K x y) : K y (A.turn x y) ∧ K (A.turn x y) x := by
  obtain ⟨z,h⟩ := p _ _ (m.edge _ _ e)
  have f := m.turn _ _ (m.turn _ _ e)
  rw [h.a.next,h.b.next] at f
  exact ⟨m.turn _ _ e,by rwa [h.a.next]⟩

theorem Painted.reached (q : Painted A v σ) (r : Real T v) (p : A.Pure) (hj : j<v.n) :
    (∃ x, Ink v σ (pt σ j) x) ∧ ∃ x, Ink v σ x (pt σ j) := by
  obtain ⟨k,d|d⟩ := (q.visible j).mp hj
  · have e := inkFrom σ r d
    exact ⟨⟨_,e⟩,⟨_,(q.cov.out p e).2⟩⟩
  · have e := inkFrom σ r d
    exact ⟨⟨_,(q.cov.out p e).1⟩,⟨_,e⟩⟩

end
end T31.Search.Surface
