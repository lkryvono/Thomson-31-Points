module
meta import T31Reader
public import T31.GlobalAtlas

@[expose] public section

/-! # The third vertex at a boundary dart lies on the same hole

`K` is the set of covered darts of a partial triangulation: darts whose left face is already known. `L` is one hole: a
closed route of uncovered darts whose reverses are covered. If the third vertex `c` of the face left of a dart of `L`
is a vertex of a covered face, then `c` lies on `L`. The proof uses the potential of `L`: it is constant on the covered
faces, it jumps at `L`, and it is constant around a vertex that is not on `L`. -/

noncomputable section
open Finset
open scoped Classical
namespace T31.Search.Surface
open Hull27 Hull27.Atlas
variable {T : Atlas} {K : Label → Label → Prop} {L : Route} {a b c x y : Label}

/-- Covered darts: closed under the rotation of the faces, and connected across edges covered on both sides. -/
structure Cov (T : Atlas) (K : Label → Label → Prop) : Prop where
  edge : ∀ x y, K x y → T.edge x y
  turn : ∀ x y, K x y → K y (T.turn x y)
  join : ∀ q : Label → Label → ℝ, (∀ x y, K x y → q x y = q y (T.turn x y)) → (∀ x y, K x y → K y x → q x y = q y x) →
    ∀ x y x' y', K x y → K x' y' → q x y = q x' y'

theorem wind_zero (h : ∀ e ∈ L, e ≠ (x, y) ∧ e ≠ (y, x)) : wind L x y = 0 := by
  unfold wind
  refine List.sum_eq_zero fun r hr => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  obtain ⟨h1, h2⟩ := h e he
  have : ¬(e.1 = x ∧ e.2 = y) := fun t => h1 (Prod.ext t.1 t.2)
  have : ¬(e.1 = y ∧ e.2 = x) := fun t => h2 (Prod.ext t.1 t.2)
  unfold mark hit
  split_ifs <;> norm_num <;> tauto

theorem wind_pos (ne : a ≠ b) (h : (a, b) ∈ L) (h' : (b, a) ∉ L) : 0 < wind L a b := by
  have nn : ∀ M : Route, (b, a) ∉ M → 0 ≤ wind M a b := by
    intro M hM
    refine List.sum_nonneg fun r hr => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    have : ¬(e.1 = b ∧ e.2 = a) := fun t => hM (by rw [← t.1, ← t.2]; exact he)
    unfold mark hit
    split_ifs <;> norm_num <;> tauto
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  have h1 : (b, a) ∉ s := fun q => h' (by simp [q])
  have h2 : (b, a) ∉ t := fun q => h' (by simp [q])
  have e : wind (s ++ (a, b) :: t) a b = wind s a b + (1 + wind t a b) := by
    unfold wind
    rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    congr 2
    simp [mark, hit, ne, ne.symm]
  rw [e]
  linarith [nn s h1, nn t h2]

/-- The potential of the hole: `p` on the face left of a dart `a b` of `L` differs from `p` on the covered faces. -/
theorem jump (ht : T.Sphere) (hK : Cov T K) (bd : ∀ e ∈ L, T.edge e.1 e.2 ∧ ¬K e.1 e.2 ∧ K e.2 e.1)
    (fl : ∀ i, flux L i = 0) (hab : (a, b) ∈ L) : ∃ p : Label → Label → ℝ, (∀ i j, T.edge i j → p i j = p j (T.turn i j)) ∧
      (∀ x y, T.edge x y → (x, y) ∉ L → (y, x) ∉ L → p x y = p y x) ∧ ∀ x y, K x y → p x y ≠ p a b := by
  obtain ⟨p, hp⟩ := ht.fill L (fun e he => (bd e he).1) fl
  have turn (i j) (ij : T.edge i j) := (hp i j ij).1
  have flat : ∀ x y, T.edge x y → (x, y) ∉ L → (y, x) ∉ L → p x y = p y x := fun x y e h1 h2 => by
    have := (hp x y e).2
    rw [wind_zero] at this
    · linarith
    · exact fun e he => ⟨fun q => h1 (q ▸ he), fun q => h2 (q ▸ he)⟩
  have con := hK.join p (fun x y h => turn x y (hK.edge _ _ h)) fun x y h1 h2 =>
    flat x y (hK.edge _ _ h1) (fun h => (bd _ h).2.1 h1) (fun h => (bd _ h).2.1 h2)
  obtain ⟨eab, nab, kba⟩ := bd _ hab
  have w := (hp a b eab).2
  have wp : 0 < wind L a b := wind_pos (ht.ne eab) hab fun h => (bd _ h).2.1 kba
  refine ⟨p, turn, flat, fun x y h e => ?_⟩
  have := con x y b a h kba
  linarith

theorem same_hole (ht : T.Sphere) (pure : T.Pure) (hK : Cov T K) (bd : ∀ e ∈ L, T.edge e.1 e.2 ∧ ¬K e.1 e.2 ∧ K e.2 e.1)
    (fl : ∀ i, flux L i = 0) (hab : (a, b) ∈ L) (old : ∃ u, K (T.turn a b) u) :
    ∃ e ∈ L, e.1 = T.turn a b ∨ e.2 = T.turn a b := by
  obtain ⟨u, hu⟩ := old
  by_contra no
  push Not at no
  obtain ⟨p, turn, flat, jmp⟩ := jump ht hK bd fl hab
  have eab := (bd _ hab).1
  obtain ⟨z, q⟩ := pure _ _ eab
  have hz : T.turn a b = z := q.a.next
  rw [hz] at hu no
  have e1 : p a b = p z a := by rw [turn a b eab, hz, turn b z q.b.edge, q.b.next]
  have fz {x} (e : T.edge z x) : p z x = p x z := flat z x e (fun h => (no _ h).1 rfl) (fun h => (no _ h).2 rfl)
  have e2 : p z a = p z u := by
    simpa using trace_at ht.toRegular p turn z (fun _ => 0)
      (fun _ e => by rw [fz (ht.rev e), sub_self, sub_self]) q.c.edge (hK.edge _ _ hu)
  exact jmp z u hu (e2.symm.trans e1.symm)

/-- An edge of the new face that is known already is the next or the previous edge of the hole. -/
theorem same_side (ht : T.Sphere) (pure : T.Pure) (hK : Cov T K) (bd : ∀ e ∈ L, T.edge e.1 e.2 ∧ ¬K e.1 e.2 ∧ K e.2 e.1)
    (fl : ∀ i, flux L i = 0) (hab : (a, b) ∈ L) :
    (K (T.turn a b) b → (b, T.turn a b) ∈ L) ∧ (K a (T.turn a b) → (T.turn a b, a) ∈ L) := by
  obtain ⟨p, turn, flat, jmp⟩ := jump ht hK bd fl hab
  have eab := (bd _ hab).1
  obtain ⟨z, q⟩ := pure _ _ eab
  have hz : T.turn a b = z := q.a.next
  rw [hz]
  have e0 : p a b = p b z := by rw [turn a b eab, hz]
  have e1 : p a b = p z a := by rw [e0, turn b z q.b.edge, q.b.next]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra n
    exact jmp z b h ((flat b z q.b.edge n fun m => (bd _ m).2.1 h).symm.trans e0.symm)
  · by_contra n
    exact jmp a z h ((flat z a q.c.edge n fun m => (bd _ m).2.1 h).symm.trans e1.symm)

/-- A partial triangulation without boundary contains every dart. -/
theorem all_covered (ht : T.Sphere) (conn : Linked (relation T) (support (relation T))) (hK : Cov T K)
    (rev : ∀ x y, K x y → K y x) (hx : K x y) {u v : Label} (e : T.edge u v) : K u v := by
  have at_v : ∀ v, (∃ u, K u v) → ∀ u, T.edge u v → K u v := fun v ⟨u, hu⟩ w hw =>
    ht.cycle v (fun i => K i v) (fun i _ hi => rev _ _ (hK.turn _ _ hi)) u (hK.edge _ _ hu) hu w hw
  have sup (i : Label) : i ∈ support (relation T) := by rw [relation_support ht.toRegular]; exact mem_univ _
  refine at_v v ?_ u e
  exact conn (fun i => ∃ u, K u i) (fun i j _ _ he hi => ⟨i, rev _ _ (at_v i hi j (ht.rev (relation_edge.mp he)))⟩)
    y (sup y) ⟨x, hx⟩ v (sup v)

/-- The mirror image -/
def flip (T : Atlas) : Atlas := ⟨T.edge, fun x y => T.turn y x⟩

theorem flip_flip (T : Atlas) : flip (flip T) = T := rfl
theorem tri_flip (r : T.Regular) (t : T.Tri u x y) : (flip T).Tri x u y :=
  ⟨⟨r.rev t.a.edge, t.a.next⟩, ⟨r.rev t.c.edge, t.c.next⟩, ⟨r.rev t.b.edge, t.b.next⟩⟩

theorem flip_pure (r : T.Regular) (p : T.Pure) : (flip T).Pure := fun _ _ e =>
  let ⟨y, t⟩ := p _ _ (r.rev e)
  ⟨y, tri_flip r t⟩

theorem flip_regular (r : T.Regular) (p : T.Pure) : (flip T).Regular where
  rev := r.rev
  ne := r.ne
  degree := r.degree
  cycle := by
    intro u P h x hx px y hy
    by_contra k
    refine r.cycle u (fun z => ¬P z) (fun z hz nz pz => nz ?_) y hy k x hx px
    obtain ⟨w, t⟩ := p _ _ hz
    rw [t.a.next] at pz
    have := h w (r.rev t.b.edge) pz
    rwa [show (flip T).turn w u = z from t.b.next] at this
  short := fun x u e => Or.inl (flip_pure r p x u e)
  clique := by
    intro x u y h1 h2 h3
    rcases r.clique u x y (r.rev h1) (r.rev h3) (r.rev h2) with t | t
    · exact Or.inl (tri_flip r t)
    · exact Or.inr (tri_flip r t.rot.rot)

theorem flip_sphere (h : T.Sphere) (p : T.Pure) : (flip T).Sphere where
  toRegular := flip_regular h.toRegular p
  fill := by
    intro L fit fl
    obtain ⟨q, hq⟩ := h.fill L fit fl
    refine ⟨fun a b => -q b a, fun a b e => ?_⟩
    obtain ⟨z, t⟩ := p _ _ (h.rev e)
    have h1 := (hq _ _ t.a.edge).1
    have h2 := (hq _ _ t.b.edge).1
    rw [t.a.next] at h1; rw [t.b.next] at h2
    refine ⟨?_, ?_⟩
    · show -q b a = -q (T.turn b a) b
      rw [t.a.next, h1, h2]
    · have := (hq _ _ e).2
      show -q b a - -q a b = _
      linarith

/-! ## Cyclic lists -/

/-- The pairs of neighbours in `a :: l ++ [z]`. -/
def steps : ℕ → List ℕ → ℕ → List (ℕ × ℕ)
  | a, [], z => [(a, z)]
  | a, b :: l, z => (a, b) :: steps b l z
def ring : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => steps a l a

theorem steps_append (l m : List ℕ) (a c z : ℕ) : steps a (l ++ c :: m) z = steps a l c ++ steps c m z := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [steps, ih]
theorem steps_fst (l : List ℕ) (a z : ℕ) : (steps a l z).map Prod.fst = a :: l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [steps, ih]
theorem steps_snd (l : List ℕ) (a z : ℕ) : (steps a l z).map Prod.snd = l ++ [z] := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [steps, ih]
theorem ring_fst (H : List ℕ) : (ring H).map Prod.fst = H := by cases H <;> simp [ring, steps_fst]
theorem ring_snd {H : List ℕ} {p : ℕ × ℕ} (h : p ∈ ring H) : p.2 ∈ H := by
  cases H with
  | nil => simp [ring] at h
  | cons a l =>
    have := List.mem_map_of_mem (f := Prod.snd) h
    simp only [ring, steps_snd, List.mem_append, List.mem_singleton] at this
    simpa [or_comm] using this
theorem ring_fst_mem {H : List ℕ} {p : ℕ × ℕ} (h : p ∈ ring H) : p.1 ∈ H := by
  rw [← ring_fst H]; exact List.mem_map_of_mem h
theorem ring_rot (l m : List ℕ) : (ring (l ++ m)).Perm (ring (m ++ l)) := by
  cases l with
  | nil => simp
  | cons a l =>
    cases m with
    | nil => simp
    | cons c m =>
      simp only [List.cons_append, ring, steps_append]
      exact List.perm_append_comm
/-- In a list without repetition every entry has one successor. -/
theorem steps_unique {l : List ℕ} {a z x y y' : ℕ} (nd : (a :: l).Nodup) (h : (x, y) ∈ steps a l z)
    (h' : (x, y') ∈ steps a l z) : y = y' := by
  have := List.inj_on_of_nodup_map (f := Prod.fst) (by rw [steps_fst]; exact nd) h h' rfl
  exact congrArg Prod.snd this

variable {H : List ℕ}
/-- The route of a hole. -/
def route (φ : ℕ → Label) (H : List ℕ) : Route := (ring H).map fun p => (φ p.1, φ p.2)

theorem flux_steps (φ : ℕ → Label) (l : List ℕ) (a z : ℕ) (i : Label) :
    flux ((steps a l z).map fun p => (φ p.1, φ p.2)) i = hit (φ a) i - hit (φ z) i := by
  induction l generalizing a with
  | nil => simp [steps, flux]
  | cons b l ih =>
    have := ih b
    simp only [flux, steps, List.map_cons, List.sum_cons] at this ⊢
    rw [this]; ring
theorem flux_route (φ : ℕ → Label) (H : List ℕ) (i : Label) : flux (route φ H) i = 0 := by
  cases H with
  | nil => simp [route, ring, flux]
  | cons a l => rw [route, ring, flux_steps, sub_self]

end T31.Search.Surface
