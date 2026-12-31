module
public import T31.LabelDeletes
public import T31.R5.End

@[expose] public section

/-! Composition of the search and analytic obligations for Remaining31.classify. -/
namespace T31.Assembly
open CaseGeometry Finset Thomson31
noncomputable section

def deg {Y : Config} (A : Faceted Y) (i : Label) := (A.neighbors i).card
def eight {Y : Config} (A : Faceted Y) := univ.filter (fun i => deg A i = 8)
def P3 := ∀ Y, minimizes Y → stationary Y → energy Y < 385.530838064 → Bounds31 Y
def P11 := ∀ {Y : Config} (A : Faceted Y), minimizes Y → Bounds31 Y → Ready31 A →
  ∀ i, deg A i ≤ 8
def P12 := ∀ {Y : Config} (A : Faceted Y), minimizes Y → Bounds31 Y → Ready31 A →
  (∀ i, deg A i ≤ 8) → (eight A).card ≤ 1

/-- A terminal of the enumeration, transported to the given physical labelling. -/
structure Plan where
  prices : Set (Search.P.PartialKey × Search.P.Entry)
  tables : Set ((ℕ → List ℕ → Prop) × Search.P.Entry × ℕ × ℕ)
  terminals : Set ℕ
  ends : Set ℕ
  labels : Set (Labels.Rates × ℕ)

variable (s : Plan)
def Prices := ∀ x ∈ s.prices, Search.P.PriceOK x.1 x.2
def Tables := ∀ x ∈ s.tables, Search.P.TableOK x.1 x.2.1 x.2.2.1 x.2.2.2
def SearchOK := Prices s → Tables s → ∀ {Y : Config} (A : Faceted Y), minimizes Y →
  Bounds31 Y → Ready31 A → (∀ i, deg A i ≤ 8) → (eight A).card ≤ 1 →
  ∃ (code : ℕ) (σ : Labels.Numbering), code ∈ s.terminals ∧ Labels.Realizes A σ code
def Route := ∀ code ∈ s.terminals, code ∈ s.ends ∨
  ∃ p, (p,code) ∈ s.labels ∧ Labels.Deletes p code
def LabelsOK := ∀ x ∈ s.labels, ∃ p T, Labels.TableOK x.1 p T
def Role {Y : Config} (A : Faceted Y) :=
  ∀ i j, i ≠ j → ¬ A.Edge i j → (¬ ∃ k, A.Edge i k ∧ A.Edge j k) → 1.049 ≤ chord Y i j
def Common := ∀ {Y : Config} (A : Faceted Y), minimizes Y → Bounds31 Y → Ready31 A → Role A

/-- The box tree supplies an actual checked leaf, its windows and its energy bound.
No identification of a face list with a realization by sorted degrees is assumed. -/
def Cover := ∀ {d : Parameters}, IsReference d → ∀ {Y : Config} (A : Faceted Y),
  minimizes Y → stationary Y → Bounds31 Y → Ready31 A → Role A →
  ∀ {σ code}, code ∈ s.ends → Labels.Realizes A σ code →
  ∃ r : Ball.Receipt (Fin 3), Ball.checkReceipt Ball.Audit.db r = true ∧ Ball.Contains r.bounds Y ∧
    (r.margin : ℝ) / 10^11 ≤ E Y - E (X d) - (r.ts.map (·.value Y)).sum

def Classification := ∀ d, IsReference d → ∀ Y, minimizes Y → stationary Y →
  ∀ A : Faceted Y, Ready31 A → T31.Congruent Y (X d)

theorem classify (geometry : P3) (degrees : P11) (count : P12) (common : Common)
    (prices : Prices s) (tables : Tables s) (search : SearchOK s) (route : Route s)
    (labels : LabelsOK s) (cover : Cover s) : Classification := by
  intro d hd Y hy st A g
  have b := geometry Y hy st (Orbit.minimum_ceiling hy)
  have m := degrees A hy b g
  obtain ⟨code,σ,mem,h⟩ := search prices tables A hy b g m (count A hy b g m)
  rcases route code mem with z | ⟨P,mem,ok⟩
  · obtain ⟨r,pass,win,lower⟩ := cover hd A hy st b g (common A hy b g) z h
    have le : E Y ≤ E (X d) := by
      rw [E_eq,E_eq]
      exact hy.2 _ ((admissible_iff _).mpr hd.2.1)
    exact Ball.Cert.receipt31 hd r pass ((admissible_iff _).mp hy.1) st le win lower
  · obtain ⟨p,T,hp⟩ := labels _ mem
    have cost := ok hp g.geo b h
    linarith [Orbit.minimum_ceiling hy]

end
end T31.Assembly
