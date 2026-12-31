module
public import T31.QCheck
public import T31.OptUnlock

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Exit
open Labels Search Search.Packed Search.Surface Assembly Search.Packed.Wild
noncomputable section

abbrev Batch := List (ℕ × Hit)
def one (a : Advice) (code : ℕ) (p : ℕ × Hit) :=
  check (fun x y => bit (qWord a code x) p.1 y) p.2
def exports (m : Method) (a : Advice) (out : ℕ → ℕ) (l : Batch) :=
  (List.range a.cuts).all fun k =>
    !(bit (out (k/span m a)) (2*(k%span m a)) 0) || l.any fun p => Nat.beq p.1 k

/-- A slice of the registry can be reused for several jobs. -/
structure Slice where
  ends : List ℕ
  rest : Routing.Lists
def Slice.keys (s : Slice) := s.ends ++ s.rest.edge ++ s.rest.near
def Slice.inPlan (s : Slice) (p : Plan) := ∀ n ∈ s.keys, n ∈ p.terminals
def routes (s : Slice) (l : Batch) := l.all (fun p => s.keys.contains p.2.code)
theorem Slice.sub {s : Slice} {p : Plan} {r : Routing.Lists}
    (ends : ∀ i ∈ s.ends, i ∈ p.ends)
    (edge : s.rest.edge ⊆ r.edge) (near : s.rest.near ⊆ r.near) :
    s.inPlan (Routing.attach p r) := by
  intro i hi
  simp only [keys,List.mem_append] at hi
  rcases hi with (a|a)|a
  · exact .inl (ends _ a)
  · exact .inr (.inl (edge a))
  · exact .inr (.inr (near a))

variable {a : Advice} {m : Method} {out : ℕ → ℕ} {code : ℕ} {l : Batch}
    {Y : Config} {A : CaseGeometry.Faceted Y} {p : Plan} {s : Slice}
    {M : Hull27.Atlas} {t : Tables31}

theorem covered (c : exports m a out l = true) (verified : l.all (one a code) = true)
    (bound : routes s l = true) (sub : s.inPlan p)
    (g : Ready31 A) (orient : Run.Orient A M) (ground : Ground M t) (seed : T31.Label)
    (away : ¬Run.Here A p) :
    CoversQ m (Search.Surface.Realizes ground seed) a out code := by
  classical
  rintro k ⟨hk,ex⟩ T v ⟨σ,rfl,_⟩ q
  have E := List.all_eq_true.mp c k (List.mem_range.mpr hk)
  rw [ex,Bool.not_true,Bool.false_or,List.any_eq_true] at E
  obtain ⟨⟨j,h⟩,mem,e⟩ := E
  change Nat.beq j k=true at e
  rw [Nat.beq_eq] at e
  subst j
  have u := List.all_eq_true.mp verified _ mem
  have n := List.all_eq_true.mp bound _ mem
  rw [List.contains_iff_mem] at n
  apply away
  obtain ⟨τ,r⟩ := realized g σ u (by
    intro x y hx hy dart
    have e : M.edge (pt σ x) (pt σ y) := (q x y hx hy dart).2.2
    have z : A.atlas.edge (pt σ x) (pt σ y) := by
      rcases orient with rfl|rfl <;> exact e
    unfold CaseGeometry.Faceted.Edge
    rw [← A.atlas_edges]
    exact decide_eq_true z)
  exact ⟨h.code,τ,sub _ n,r⟩
end
end T31.Exit

-- The local theorem audit includes private lemmas.
