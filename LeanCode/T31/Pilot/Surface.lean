module
public import T31.Pilot.Wheel
public import T31.GeoStarts
public import T31.QLegacy

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
noncomputable section
namespace T31.Solve
open CaseGeometry Assembly Search Search.Surface Search.Packed Search.Packed.Pilot

theorem words_spec {w : List ℕ} {n : ℕ} (h : w∈words n) :
    w.length=n ∧ ∀ g∈w, g∈[4,5,6,7,8] := by
  induction n generalizing w with
  | zero =>
    simp only [words,List.mem_singleton] at h
    subst w
    simp
  | succ n ih =>
    rw [words,List.mem_flatMap] at h
    obtain ⟨x,hx,p⟩ := h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp p
    obtain ⟨e,u⟩ := ih hv
    exact ⟨by simp [e],fun g hg => (List.mem_cons.mp hg).elim (fun eq => eq.symm ▸ hx) (u g)⟩

theorem launch {t : Tables31} {n : ℕ} {w : List ℕ} (h : w∈rootList t n) :
    (rootKey w,Wheel.header n w)∈Wheel.starts t n n [] := by
  obtain ⟨h,p⟩ := List.mem_filter.mp h
  rw [Bool.and_eq_true] at p
  obtain ⟨f,c⟩ := p
  obtain ⟨len,b⟩ := words_spec h
  exact Wheel.cover w len b f c

theorem sameHeader (n : ℕ) (w : List ℕ) : rawRow (Wheel.header n w)=fanHeader n w := by
  funext c j
  have eq (i : ℕ) : Wheel.column n w i j.val=fanColumn n w i j.val := by
    unfold Wheel.column Wheel.plane fanColumn
    by_cases h : i<31
    · rw [if_pos (show i<35 by omega),if_pos h,if_pos h]
      rfl
    · rw [if_neg h,if_neg h]
      rfl
  by_cases u : c=Col.lane
  · subst c;rfl
  have lo : idx c < 40 := by cases c <;> first | decide | contradiction
  have val : rawRow (Wheel.header n w) c j =
      (Wheel.header n w).testBit (32*idx c+j.val) := by cases c <;> first | rfl | contradiction
  exact val.trans ((Wheel.headerAt n w _ _ lo j.isLt).trans (eq _))

def plan (codes : List ℕ) : Assembly.Plan := ⟨∅,∅,{k | k ∈ codes},∅,∅⟩

variable {Y : Config} (A : Faceted Y)
def StarPrice (t : Tables31) (book : Request → Prop) (initial : P.Entry → Prop) :=
  ∃ (charge : Label → ℕ) (p : P.Entry), initial p ∧
  ∀ M, Run.Orient A M → ∀ g : Ground M t, ∀ seed, Favorable M (center t) charge seed →
    ∀ u, (∀ σ, Numbered M seed (center t) σ u → P.PriceOK (Star.allows t (g.target σ)) p) ∧
      book (Pilot.P13 t (Pinned g seed (center t) u))

def FacePrice (t : Tables31) (book : Request → Prop) :=
  ∀ M, Run.Orient A M → ∀ g : Ground M t, ∀ seed u, book (Pilot.P16 t (Pinned g seed (center t) u))

variable {A} {t : Tables31} {M : Hull27.Atlas} {codes : List ℕ}

theorem banned {j : Exit6.Job} (ok : j.Bound codes) (sh : Exit6.Roster codes)
    (a : Actual A) (orient : Run.Orient A M) (g : Ground M t) (seed : Label)
    (u : ℕ → Label) (away : ¬ Run.Here A (plan codes)) {k : ℕ} (e : k∈j.exits) :
    Outside (Pinned g seed (center t) u) (j.cuts,j.code,k) := by
  intro T v h q
  exact Exit6.Job.clear ok sh (fun _ m => m) a.ready orient g seed away
    (a:=Pilot.dead j.cuts) rfl e (unpin h) q

theorem classify {book : Request → Prop} {initial : P.Entry → Prop}
    {mail : (Pilot.Job → Prop) → Prop}
    (proven : ∀ {Ω : Family}, Atlas t Ω → Turning t Ω →
      book (Pilot.P13 t Ω) → book (Pilot.P16 t Ω) → mail (Outside Ω) →
      ∀ {p : P.Entry}, initial p → All t Ω (center t) p (Wheel.starts t (center t) (center t) []))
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
  rcases check _ (launch mem) with burn|no
  · obtain ⟨_,_,⟨σ,_,q,_⟩,_⟩ := root
    exact q.notFired g (start σ q) burn
  · apply no
    rw [sameHeader]
    exact root
end T31.Solve
end
