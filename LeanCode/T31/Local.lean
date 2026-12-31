module
meta import T31Reader
public import T31.Legal

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
namespace T31.Search
variable {t : Target} {v : View}

-- The structural stop is sound as soon as the proposed new directed edges
-- embed into the completion. Check all changed pairs, that are edges.
theorem pairStop {e : Nat → Nat → Prop} (emb : ∀ i j, e i j → t.adj i j)
    {a b x y z : Nat} (ab : a ≠ b) (edge : t.adj a b) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ax : e a x) (bx : e b x) (ay : e a y) (by' : e b y) (az : e a z) (bz : e b z) :
    False := by
  rcases t.two ab edge (emb _ _ ax) (emb _ _ bx) (emb _ _ ay) (emb _ _ by')
      (emb _ _ az) (emb _ _ bz) with r|r|r
  · exact xy r
  · exact xz r
  · exact yz r

def possible (v : View) (x h : Nat) :=
  v.free h ∧ v.drawn x ≤ h ∧ 4 ≤ h ∧ h ≤ 8

theorem actualPossible (R : Real t v) {x : Nat} (used : x < v.n) (blank : v.lab x = 0) :
    possible v x (t.deg x) := by
  have hx := Nat.lt_of_lt_of_le used R.size
  exact ⟨R.openLab hx (.inr blank),(R.bounded used).1,t.degrees _ hx⟩

-- Descend from the largest degree. At each pass higher quotas are exhausted,
-- and the masks for lower values still describe the current quotas.
theorem forcedDegree (R : Real t v) {x h : Nat} (used : x < v.n) (blank : v.lab x = 0)
    (higher : ∀ g, h < g → ¬v.free g)
    (lower : ∀ g, g < h → v.free g → g < v.drawn x) : t.deg x = h := by
  obtain ⟨free,draw,_⟩ := actualPossible R used blank
  rcases Nat.lt_trichotomy (t.deg x) h with lt|eq|gt
  · exact False.elim (Nat.not_lt_of_ge draw (lower _ lt free))
  · exact eq
  · exact False.elim (higher _ gt free)

theorem noLabelStop (R : Real t v) {x : Nat} (used : x < v.n) (blank : v.lab x = 0)
    (none : ∀ g, ¬possible v x g) : False :=
  none _ (actualPossible R used blank)

-- Scalar meaning of the shift by one slot in branch31. For a live bit at
-- slot i, either this slot chooses it or the very next slot must retain it.
def Tails (todo take : Nat → Nat) (w : Nat) :=
  ∀ i, i < w → ∀ c, (todo i).testBit c = true → (take i).testBit c = false →
    i+1 < w ∧ (todo (i+1)).testBit c = true

theorem residualComplete {todo take : Nat → Nat} {w i c : Nat} (links : Tails todo take w)
    (hi : i < w) (live : (todo i).testBit c = true) :
    ∃ k, i ≤ k ∧ k < w ∧ (take k).testBit c = true ∧
      ∀ j, i ≤ j → j ≤ k → (todo j).testBit c = true := by
  suffices ∀ n j, w = j+n → j < w → (todo j).testBit c = true →
      ∃ k, j ≤ k ∧ k < w ∧ (take k).testBit c = true ∧
      ∀ z, j ≤ z → z ≤ k → (todo z).testBit c = true from
    this (w-i) i (by omega) hi live
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro j e hj hj'
    cases h : (take j).testBit c with
    | true => exact ⟨j,Nat.le_refl _,hj,h,fun z l r => by rwa [show z = j by omega]⟩
    | false =>
      obtain ⟨hj1,hm⟩ := links j hj c hj' h
      obtain ⟨k,le,lt,take',rest⟩ := ih (j+1) (by omega) hj1 hm
      refine ⟨k,by omega,lt,take',fun z l r => ?_⟩
      by_cases ze : z = j
      · rwa [ze]
      · exact rest z (by omega) r

-- Admissibility of the external P13/P16 price oracle and the face bound are
-- deliberately hypotheses. A selected center earns at most its true fee.
structure Prices (t : Target) where
  fee : Nat → Nat → Nat
  budget : ∀ lane, lane < 4 → ∀ vs : List Nat, vs.Nodup →
    (∀ v ∈ vs, v < 31) → (vs.map (fee lane)).sum ≤ 10000000

theorem priceStop (p : Prices t) {lane : Nat} (valid : lane < 4)
    {vs : List Nat} (nd : vs.Nodup) (bound : ∀ v ∈ vs, v < 31)
    {q : Nat → Nat} (admissible : ∀ v ∈ vs, q v ≤ p.fee lane v)
    (paid : 10000000 < (vs.map q).sum) : False := by
  have mono : ∀ ws : List Nat, (∀ v ∈ ws, q v ≤ p.fee lane v) →
      (ws.map q).sum ≤ (ws.map (p.fee lane)).sum := by
    intro ws
    induction ws with
    | nil => intro _; exact Nat.le_refl _
    | cons v xs ih =>
      intro h
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (h v (by simp)) (ih (fun u hu => h u (by simp [hu])))
  exact Nat.not_lt_of_ge (Nat.le_trans (mono vs admissible) (p.budget lane valid vs nd bound)) paid

end T31.Search
