module
public import T31.Pilot.Prefix
public import T31.Pilot.Surface
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
noncomputable section
namespace T31.Solve
open CaseGeometry Assembly Search Search.Surface Search.Packed Search.Packed.Pilot
theorem newLaunch {t : Tables31} {n : ℕ} {w : List ℕ} (h : w∈rootList t n) :
    (rootKey w,Wheel.header n w)∈Prefix.start t n := by
  obtain ⟨h,p⟩ := List.mem_filter.mp h
  rw [Bool.and_eq_true] at p
  obtain ⟨f,c⟩ := p
  obtain ⟨len,b⟩ := words_spec h
  exact Prefix.covered t n w len b f c

variable {Y : Config} {A : Faceted Y} {t : Tables31} {codes : List ℕ}
theorem byPrefix {book : Request → Prop} {initial : P.Entry → Prop}
    {mail : (Pilot.Job → Prop) → Prop}
    (proven : ∀ {Ω : Family}, Atlas t Ω → Turning t Ω →
      book (Pilot.P13 t Ω) → book (Pilot.P16 t Ω) → mail (Outside Ω) →
      ∀ {p : P.Entry}, initial p → All t Ω (center t) p (Prefix.start t (center t)))
    (a : Actual A) (eq : classOf A.atlas=t)
    (stars : StarPrice A t book initial) (fees : FacePrice A t book)
    (exits : ∀ M, Run.Orient A M → ∀ g : Ground M t, ∀ seed u,
      ¬ Run.Here A (plan codes) → mail (Outside (Pinned g seed (center t) u))) :
    ∃ (code : ℕ) (σ : Labels.Numbering), code ∈ codes ∧ Labels.Realizes A σ code := by
  change Run.Here A (plan codes)
  by_contra away
  obtain ⟨charge,p,ini,cost⟩ := stars
  have fresh := favorableWheel a.ready a.max a.eight charge
  rw [eq] at fresh
  obtain ⟨seed,M,u,ori,cheap,mem,g,root⟩ := fresh
  have turns : Turning t (Pinned g seed (center t) u) := by
    rintro T v ⟨σ,rfl,_⟩ _
    exact rotation g σ
  obtain ⟨start,stars⟩ := cost M ori g seed cheap u
  have check := proven (g.pinned seed (center t) u) turns stars (fees M ori g seed u)
    (exits M ori g seed u away) ini
  rcases check _ (newLaunch mem) with burn|no
  · obtain ⟨_,_,⟨σ,_,q,_⟩,_⟩ := root
    exact q.notFired g (start σ q) burn
  · apply no
    rw [sameHeader]
    exact root
end T31.Solve
end
