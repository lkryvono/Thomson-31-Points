module
public import T31.WildCount
public import T31.Pilot.Surface

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild.Settle
open CaseGeometry Face P16 Finset Rims Lanes FP
noncomputable section
open Surface
variable {Y : Config} {A : Faceted Y} {σ : Chart} {T : Target}
  {F : Order} {D : Swap} {m l : ℕ → ℕ} {n i j c : ℕ}

def parcel (σ : Chart) (p : Three ℕ) : Finset Person := {pt σ p.x,pt σ p.y,pt σ p.z}

theorem distinct (p : Three ℕ) (h : ordered p) :
    p.x≠p.y ∧ p.y≠p.z ∧ p.z≠p.x := by
  dsimp only [ordered,sort] at h
  omega

theorem site (g : Ready31 A) (edges : ∀ i j, T.adj i j → A.Edge (pt σ i) (pt σ j))
    {p : Three ℕ} (h : triangle T p) : parcel σ p ∈ A.tiles := by
  obtain ⟨xy,yz,zx⟩ := distinct p h.1
  have a := edges _ _ (h.2.2 _ _ (.inl rfl) (.inr (.inl rfl)) xy)
  have b := edges _ _ (h.2.2 _ _ (.inr (.inl rfl)) (.inr (.inr rfl)) yz)
  have c := edges _ _ (h.2.2 _ _ (.inr (.inr rfl)) (.inl rfl) zx)
  exact g.geo.facial (CaseGeometry.triangle_in_faces A.mask_sym
    ⟨g.sphere.ne a,g.sphere.ne b,g.sphere.ne c,a,b,c⟩)

theorem imageBack {p : Three ℕ} (h : triangle T p) :
    (parcel σ p).image (nm σ) = {p.x,p.y,p.z} := by
  have a := h.2.1 _ (.inl rfl)
  have b := h.2.1 _ (.inr (.inl rfl))
  have c := h.2.1 _ (.inr (.inr rfl))
  simp [parcel,nm_pt _ a,nm_pt _ b,nm_pt _ c]

theorem sortedSet (p : Three ℕ) :
    ({(sort p).x,(sort p).y,(sort p).z}:Finset ℕ)={p.x,p.y,p.z} := by
  ext k
  simp only [mem_insert,mem_singleton,sort]
  omega

theorem uniqueSet (p q : Three ℕ) (hp : p.x<p.y ∧ p.y<p.z) (hq : q.x<q.y ∧ q.y<q.z)
    (e : ({p.x,p.y,p.z}:Finset ℕ)={q.x,q.y,q.z}) : p=q := by
  have a := Finset.ext_iff.mp e
  have ax := (a p.x).mp (by simp)
  have ay := (a p.y).mp (by simp)
  have az := (a p.z).mp (by simp)
  simp only [mem_insert,mem_singleton] at ax ay az
  cases p; cases q;dsimp only at hp hq ax ay az;congr 1 <;> omega

theorem noRepeat (faces : OrderedFaces T F n) :
    Set.InjOn (fun j => parcel σ (F j)) ↑(range n) := by
  intro i hi j hj eq
  have a := mem_range.mp hi
  have b := mem_range.mp hj
  have same := congrArg (fun s : Finset Person => s.image (nm σ)) eq
  dsimp only at same
  rw [imageBack (faces.1 i a),imageBack (faces.1 j b),←sortedSet,← sortedSet (F j)] at same
  have e := uniqueSet _ _ (faces.1 i a).1 (faces.1 j b).1 same
  rcases lt_trichotomy i j with u|u|u
  · have := faces.2 i j u b
    rw [e] at this
    exact (lt_irrefl _ this).elim
  · exact u
  · have := faces.2 j i u a
    rw [e] at this
    exact (lt_irrefl _ this).elim

theorem boundsOf (h : OrderedFaces T F n) (hj : j<n) (c : ℕ) : (F j).get c < 31 := by
  apply (h.1 j hj).2.1
  unfold Three.get contains;split_ifs <;> tauto

def side (Y : Config) (σ : Chart) (f : Three ℕ) (c : ℕ) : ℝ :=
  chord Y (pt σ (f.get ((c+1)%3))) (pt σ (f.get ((c+2)%3)))

theorem sameSide (Y : Config) (σ : Chart) (h : OrderedFaces T F n)
    (a : Across F n D) (hc : c<3) (hj : j<n) :
    side Y σ (F j) c = side Y σ (F (D c j)) c := by
  obtain ⟨u,_,e⟩ := a c hc j hj
  have eq {x y z w : ℕ} (x1 : x<31) (y1 : y<31) (z1 : z<31) (w1 : w<31)
      (k : min x y+32*max x y=min z w+32*max z w) :
      chord Y (pt σ x) (pt σ y) = chord Y (pt σ z) (pt σ w) := by
    rcases show x=z ∧ y=w ∨ x=w ∧ y=z by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact Labels.rev Y _ _
  exact eq (boundsOf h hj _) (boundsOf h hj _) (boundsOf h u _) (boundsOf h u _) e

def outgoing (Y : Config) (σ : Chart) (f : Fold) (F : Order) (L : ℕ → ℕ) (D : Swap)
    (c j : ℕ) :=
  f.T (nth F L c (D c j)+5-nth F L c j) (side Y σ (F j) c)

theorem balance (Y : Config) (σ : Chart) {f : Fold} (v : f.Valid)
    (h : OrderedFaces T F n) (a : Across F n D)
    {L : ℕ → ℕ} (hl : ∀ i, i<31 → L i<6) (hc : c<3) :
    ∑ j ∈ range n, outgoing Y σ f F L D c j = 0 := by
  let q := outgoing Y σ f F L D c
  have eq : ∑ j ∈ range n, q j = ∑ j ∈ range n, -q j := by
    refine sum_nbij' (D c) (D c) ?_ ?_ ?_ ?_ ?_
    · exact fun i hi => mem_range.mpr (a c hc i (mem_range.mp hi)).1
    · exact fun i hi => mem_range.mpr (a c hc i (mem_range.mp hi)).1
    · exact fun i hi => (a c hc i (mem_range.mp hi)).2.1
    · exact fun i hi => (a c hc i (mem_range.mp hi)).2.1
    intro i hi
    have l := mem_range.mp hi
    obtain ⟨u,r,_⟩ := a c hc i l
    dsimp only [q,outgoing]
    rw [r,←sameSide Y σ h a hc l]
    exact v.transfer _ (hl _ (boundsOf h l _)) _ (hl _ (boundsOf h u _)) _
  rw [sum_neg_distrib] at eq
  change ∑ j ∈ range n, q j = 0
  linarith

end
end T31.Search.Packed.Wild.Settle
