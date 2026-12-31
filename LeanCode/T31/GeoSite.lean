module
meta import T31Reader
public import T31.GeoPin

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed CaseGeometry
open scoped Classical
noncomputable section

variable {A M : Hull27.Atlas} {t : Tables31} {Y : Config} {B : Faceted Y}
  {seed : Hull27.Label} {n i j g : ℕ} {u : ℕ → Hull27.Label} {σ ρ : Chart}
  {G : Ground M t} {v : View} {T : Target}

theorem Tour.rim (q : Tour M seed n u) (G : Ground M t) :
    (range n).image u=M.nbr seed := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_nbr.mpr (G.sphere.rev (q.face i (mem_range.mp hi)).a.edge)
  · rw [card_image_of_injOn,q.size,card_range]
    intro i hi j hj
    exact q.distinct i j (mem_range.mp hi) (mem_range.mp hj)

theorem Numbered.site (q : Numbered M seed (center t) σ u) (G : Ground M t) (hi : i<31) :
    Star.location t i =
      if pt σ i=seed then 0 else if M.edge (pt σ i) seed then 1 else 2 := by
  let n := center t
  have low := (q.bounds G).2
  have atZero : pt σ i=seed ↔ i=0 :=
    ⟨fun h => pt_inj hi (by decide : 0<31) (h.trans q.first.symm),by rintro rfl;exact q.first⟩
  have adj : M.edge (pt σ i) seed ↔ 0 < i ∧ i≤n := by
    constructor
    · intro e
      have m := mem_nbr.mpr (G.sphere.rev e)
      rw [←q.tour.rim G] at m
      obtain ⟨j,hj,h⟩ := mem_image.mp m
      have z := mem_range.mp hj
      have := pt_inj (by omega : j+1<31) hi ((q.labels j z).trans h)
      unfold n
      omega
    · rintro ⟨pos,le⟩
      have h := q.tour.face (i-1) (show i-1<n by omega)
      have e := q.labels (i-1) (show i-1<n by omega)
      rw [Nat.sub_add_cancel pos] at e
      exact e.symm ▸ h.a.edge
  change (if i=0 then 0 else if i≤n then 1 else 2)=_
  simp only [atZero,adj]
  split_ifs <;> omega

theorem favorableFlip (e : M=A ∨ M=flip A) (s : Hull27.Label → ℕ) :
    Favorable A n s seed → Favorable M n s seed := by
  rcases e with rfl | rfl <;> exact id

theorem favorableWheel (g : Ready31 B)
    (up : ∀ i, Assembly.deg B i ≤ 8) (one : (Assembly.eight B).card ≤ 1) (s : Hull27.Label → ℕ) :
    let t := classOf B.atlas
    let n := center t
    ∃ seed M u, (M=B.atlas ∨ M=flip B.atlas) ∧ Favorable M n s seed ∧
      degreeWord M n u ∈ rootList t n ∧
      ∃ G : Ground M t, Models t (Pinned G seed n u) (fanHeader n (degreeWord M n u)) := by
  obtain ⟨seed,cheap⟩ := pickSeed _ _ s (centerPos g)
  obtain ⟨u,h⟩ := tourOfReady g seed
  have e : Assembly.deg B seed = center (classOf B.atlas) := by
    have := cheap.1
    rw [B.nbr_eq] at this
    exact this
  rw [e] at h
  obtain ⟨M,w,σ,ori,G,p,m⟩ := pickRoot (fromReady g up one (classExact _)) h
  exact ⟨seed,M,w,ori,favorableFlip ori _ cheap,m,G,p.pinned G (centerFirst _)⟩

end
end T31.Search.Surface
