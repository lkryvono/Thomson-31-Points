module
public import T31.PaidRoutes8
public import T31.R6.Finish

/-!
# From the boxes to the theorem

`Pay8` is the statement about one box, `Bills8` the statement about a list of boxes, and `Group8` the
statement about a list of triangulations with their boxes. `finish8` derives the theorem from the list of
the possible classes, the searches in these classes, and the statement about all boxes.
-/

@[expose] public section
namespace T31.Assembly.Production
open T31.NetPaid CaseGeometry Thomson31
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section

/-- Each physical energy module exports one Pay8 proof. Join these without importing
the price inputs or private search trees. -/
def Bills8 (xs : List Cert.Stamp) := ∀ z ∈ xs, Pay8 z
def Group8 (g : List Entry) := ∀ a ∈ g, Bills8 a.2
theorem nil8 : Bills8 [] := by intro z h;cases h
theorem cons8 {z : Cert.Stamp} {xs : List Cert.Stamp} (h : Pay8 z)
    (tail : Bills8 xs) : Bills8 (z :: xs) := by
  intro u e
  rcases List.mem_cons.mp e with rfl|e
  · exact h
  exact tail u e
theorem one8 (c : ℕ) {zs : List Cert.Stamp} (pay : Bills8 zs) : Group8 [(c,zs)] := by
  intro u h
  rw [List.mem_singleton.mp h]
  exact pay
theorem both8 {xs ys : List Entry} (a : Group8 xs) (b : Group8 ys) : Group8 (xs ++ ys) := by
  intro u h
  exact (List.mem_append.mp h).elim (a u) (b u)
theorem payments8 (p : Group8 roster8) : Payments8 := p

/-- One complete job across its own, possibly smaller, terminal list. -/
def Hit8 {Y : Config} (A : Faceted Y) (s : Plan) :=
  ∃ (code : ℕ) (σ : Labels.Numbering), code ∈ s.terminals ∧ Labels.Realizes A σ code
theorem emit8 {Y : Config} {A : Faceted Y} {cs : List ℕ} {s : Plan}
    (attach : ∀ i ∈ cs, i ∈ s.terminals)
    (found : ∃ (code : ℕ) (σ : Labels.Numbering), code ∈ cs ∧ Labels.Realizes A σ code) :
    Hit8 A s := by
  obtain ⟨code,σ,mem,e⟩ := found
  exact ⟨code,σ,attach _ mem,e⟩
def Live8 (s : Plan) := ∀ {Y : Config} (A : Faceted Y), Actual A →
  Census.index A ∈ Census.live → Hit8 A s

/-- The terminal lists supply Route and LabelsOK. Each live class supplies one Hit8.
Only payments, and no energy proof internals, cross the graph boundary. -/
theorem classify8 (s : Plan) (ends : ∀ c ∈ s.ends, c ∈ roster8.map Prod.fst)
    (counts : Counts) (live : Live8 s) (route : Route s)
    (prices : LabelsOK s) (paid : Payments8) : Classification := by
  intro d hd Y hy st A g
  have b := T31.p3 Y hy st (Orbit.minimum_ceiling hy)
  have m := T31.degree31 A hy b g
  have o := T31.eights31 A hy b g m
  have a : Actual A := ⟨hy,b,g,m,o⟩
  have now := Census.classify g m o (counts A a)
  obtain ⟨code,σ,mem,h⟩ := live A a now
  rcases route code mem with z | ⟨P,mem,ok⟩
  · exact settled8 s paid hd A a (ends code z) h
  obtain ⟨p,T,hp⟩ := prices _ mem
  have cost := ok hp g.geo b h
  linarith only [cost,Orbit.minimum_ceiling hy]

theorem finish8 (s : Plan) (ends : ∀ c ∈ s.ends, c ∈ roster8.map Prod.fst)
    (counts : Counts) (live : Live8 s) (route : Route s)
    (prices : LabelsOK s) (paid : Payments8) : Thomson31.Statement :=
  T31.from_classify (classify8 s ends counts live route prices paid)
end
end T31.Assembly.Production
