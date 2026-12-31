module
meta import T31Reader
public import T31.GeoAtlas
public import T31.GeoFormat

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed CaseGeometry
open scoped Classical
noncomputable section

def classOf (A : Hull27.Atlas) : Tables31 :=
  ⟨count A 4,count A 5,count A 6,count A 7,count A 8⟩
def center (t : Tables31) : ℕ :=
  if t.d8>0 then 8 else if t.d7>0 then 7 else if t.d4>0 then 4 else 5
def Present (B : Hull27.Atlas) (seed : Hull27.Label) (t : Tables31) (P : Row) :=
  ∃ A, (A=B ∨ A=flip B) ∧ ∃ G : Ground A t, Models t (Realizes G seed) P

variable {A : Hull27.Atlas} {t : Tables31} {Y : Config} {B : Faceted Y}
  {seed : Hull27.Label} {n i j g : ℕ} {u : ℕ → Hull27.Label} {σ : Chart}

theorem classExact (A : Hull27.Atlas) (g : ℕ) (lo : 4 ≤ g) (hi : g ≤ 8) :
    count A g=classCount (classOf A) g := by
  interval_cases g <;> rfl
theorem centerFirst (t : Tables31) (p : t.d8=1) : center t=8 := by simp [center,p]

theorem centerExists (g : Ready31 B) :
    ∃ i, Assembly.deg B i=center (classOf B.atlas) := by
  have pos (j) : 0<count B.atlas j ↔ ∃ i, Assembly.deg B i=j := by
    rw [count,card_pos]
    constructor
    · rintro ⟨i,hi⟩
      have q := (mem_filter.mp hi).2
      rw [B.nbr_eq] at q
      exact ⟨i,q⟩
    · rintro ⟨i,h⟩
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [B.nbr_eq]; exact h⟩⟩
  have lower : ∃ i, Assembly.deg B i < 6 := by
    by_contra! h
    have low : (∑ _ : T31.Label, 6:ℕ)  ≤  ∑ i, (B.neighbors i).card :=
      Finset.sum_le_sum (fun i _ => h i)
    rw [g.degrees] at low
    norm_num [Finset.sum_const,T31.Label] at low
  unfold center
  split
  next h => exact (pos 8).mp h
  split
  next h => exact (pos 7).mp h
  split
  next h => exact (pos 4).mp h
  next h =>
    obtain ⟨i,e⟩ := lower
    have le : 4 ≤ Assembly.deg B i := g.four i
    have ne : Assembly.deg B i≠4 := fun q => h ((pos 4).mpr ⟨i,q⟩)
    exact ⟨i,by omega⟩

theorem Numbered.model (q : Numbered A seed n σ u) (G : Ground A t)
    (first : t.d8=1 → n=8) : Models t (Realizes G seed) (fanHeader n (degreeWord A n u)) := by
  let T := G.target σ
  have p := q.initialProper G
  exact ⟨T,initial T t n,⟨σ,rfl,q.first,Nat.succ_pos _,q.paint G T t,
    wheelRings T t (q.bounds G).1⟩,p,q.enc G first,fun j _ _ => capBlank _ _ j⟩

-- Fix any center, including one picked from the average-price argument.
theorem rootFor (g : Ready31 B)
    (up : ∀ i, Assembly.deg B i  ≤  8) (one : (Assembly.eight B).card  ≤  1)
    (counts : ∀ j, 4 ≤ j → j ≤ 8 → count B.atlas j=classCount t j)
    (degree : Assembly.deg B seed=n) (first : t.d8=1 → n=8) :
    ∃ w∈rootList t n, Present B.atlas seed t (fanHeader n w) := by
  obtain ⟨a,p⟩ := tourOfReady g seed
  rw [degree] at p
  obtain ⟨D,v,ρ,ori,h,q,mem⟩ := pickRoot (fromReady g up one counts) p
  exact ⟨_,mem,D,ori,h,q.model h first⟩

-- Class priority used by the main run. All canonical words, before price deaths.
theorem rootCoverage (g : Ready31 B)
    (up : ∀ i, Assembly.deg B i  ≤  8) (one : (Assembly.eight B).card  ≤  1) :
    let t := classOf B.atlas
    let n := center t
    ∃ seed w, Assembly.deg B seed=n ∧ w∈rootList t n ∧
        Present B.atlas seed t (fanHeader n w) := by
  obtain ⟨i,hi⟩ := centerExists g
  obtain ⟨w,mem,p⟩ := rootFor g up one (classExact _) hi (centerFirst _)
  exact ⟨i,w,hi,mem,p⟩

end
end T31.Search.Surface
