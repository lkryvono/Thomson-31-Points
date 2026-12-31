module
public import T31.QPublic
public import T31.QBit

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Exit6
open Labels Search Search.Packed Search.Surface Assembly Search.Packed.Wild
noncomputable section

def Hit.real (t : Hit) : Exit.Hit := ⟨t.code,t.forth,t.back⟩
theorem once_eq {α} (f : α → ℕ) (l : List α) (s : ℕ) :
    once f l s = Exit.once f l s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp only [once,Exit.once,ih];rfl
theorem bits_eq {α} (f : α → ℕ) (l : List α) :
    bits f l = Exit.bits f l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [bits,Exit.bits,ih]
theorem shape_eq (n : ℕ) : shape n = Exit.shape n := by
  simp only [shape,balanced,once_eq,bits_eq]
  rfl
theorem light_eq (w : ℕ → ℕ → Bool) (t : Hit) : light w t = Exit.light w t.real := by rfl

theorem Job.clear {j : Job} {codes : List ℕ} (h : j.Bound codes) (s : Roster codes)
    {p : Plan} (sub : ∀ i ∈ codes, i ∈ p.terminals)
    {Y : Config} {A : CaseGeometry.Faceted Y} {M : Hull27.Atlas} {t : Tables31}
    (g : Ready31 A) (orient : Run.Orient A M) (ground : Ground M t) (seed : T31.Label)
    (away : ¬ Run.Here A p)
    {a : Advice} (eq : a.cuts = j.cuts)
    {k : ℕ} (e : k ∈ j.exits) {T : Target} {v : View}
    (u : Search.Surface.Realizes ground seed T v) (q : QSub a j.code k T) : False := by
  classical
  obtain ⟨σ,rfl,_⟩ := u
  obtain ⟨r,m,x,y⟩ := Job.exact h s e
  rw [shape_eq] at x
  rw [light_eq] at y
  have E (i j' : ℕ) : j.bit k i j' = Packed.bit (qWord a j.code i) k j' := by
    unfold qWord
    rw [eq]
    rfl
  obtain ⟨τ,l⟩ := Exit.pictured g σ y x (by
    intro i j' hi hj dart
    rw [E] at dart
    have d : M.edge (pt σ i) (pt σ j') := (q i j' hi hj dart).2.2
    have z : A.atlas.edge (pt σ i) (pt σ j') := by
      rcases orient with rfl|rfl <;> exact d
    unfold CaseGeometry.Faceted.Edge
    rw [← A.atlas_edges]
    exact decide_eq_true z)
  exact away ⟨r.code,τ,sub _ m,l⟩
end
end T31.Exit6

-- The local theorem audit includes private lemmas.
