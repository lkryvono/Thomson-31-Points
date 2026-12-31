module
public import T31.QBlock

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Exit
open Labels Search Search.Packed Search.Surface Assembly Finset Search.Packed.Wild
noncomputable section

def forceBool (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive:=fun _ => Bool) (f 0) (fun k _ => f (Nat.succ k)) n
theorem force_eq (n : ℕ) (f : ℕ → Bool) : forceBool n f = f n := by cases n <;> rfl
/-- Distinct bit positions suffice even if a proposed numbering is lossy.
A collision can only make the validator return false. -/
def once {α : Type} (f : α → ℕ) : List α → ℕ → Bool
  | [],_ => true
  | x::xs,s => forceBool (f x) fun q => forceBool s fun t => !(t.testBit q) && once f xs (t ||| 2^q)
theorem unique {α : Type} {f : α → ℕ} (l : List α) (s : ℕ) (h : once f l s = true) :
    l.Nodup ∧ ∀ x ∈ l, s.testBit (f x) = false := by
  induction l generalizing s with
  | nil => simp
  | cons a t ih =>
    rw [once,force_eq,force_eq,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨q,x⟩ := ih _ h.2
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at x
    refine ⟨List.nodup_cons.mpr ⟨fun m => (x a m).2 rfl,q⟩,?_⟩
    intro b u
    rcases List.mem_cons.mp u with rfl|u
    · exact h.1
    · exact (x b u).1

def bits {α : Type} (f : α → ℕ) : List α → ℕ
 | [] => 0
 | a::l => 2^(f a) ||| bits f l

theorem memberBit {α : Type} {f : α → ℕ} (l : List α) (e : ℕ) :
    (bits f l).testBit e = true ↔ ∃ z ∈ l, f z = e := by
  induction l with
  | nil => simp [bits]
  | cons a l ih =>
    simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    simp

def dir (a : Arrow) := 32*a.1+a.2
def balanced (d : List Arrow) :=
  once dir d 0 && (d.all fun a => Nat.blt a.1 32 && Nat.blt a.2 32) &&
    Nat.beq (bits dir d) (bits (fun a => dir a.swap) d)

theorem balance_of {d : List Arrow} (h : balanced d = true) :
    (d.map Prod.swap).Perm d := by
  simp only [balanced,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq,Nat.beq_eq] at h
  symm
  apply ((unique d _ h.1.1).1.subperm ?_).perm_of_length_le
  · rw [List.length_map]
  intro a u
  have b := h.1.2 a u
  have m := (memberBit (f:=dir) d (dir a)).mpr ⟨a,u,rfl⟩
  rw [h.2,memberBit] at m
  obtain ⟨z,k,eq⟩ := m
  have q := h.1.2 z k
  refine List.mem_map.mpr ⟨z,k,?_⟩
  simp only [dir,Prod.fst_swap,Prod.snd_swap] at eq
  apply Prod.ext <;> simp only [Prod.fst_swap,Prod.snd_swap] <;> omega

def shape (s : ℕ) :=
  let v := faces s
  Nat.beq v.length 58 && once (fun x => x%4153) (v.map mark) 0 && balanced (darts s)
def light (w : ℕ → ℕ → Bool) (h : Hit) :=
  names h && (faces h.code).all (face h w)
def quick (a : Advice) (code : ℕ) (p : ℕ × Hit) :=
  light (fun x y => bit (qWord a code x) p.1 y) p.2
variable {h : Hit} {w : ℕ → ℕ → Bool} {Y : Config} {A : CaseGeometry.Faceted Y}
theorem pictured (g : Ready31 A) (σ : Chart) (passed : light w h = true)
    (test : shape h.code = true)
    (ad : ∀ i j, i<31 → j<31 → w i j=true → A.Edge (pt σ i) (pt σ j)) :
    ∃ τ : Numbering, Labels.Realizes A τ h.code := by
  simp only [light,Bool.and_eq_true,List.all_eq_true,face,Nat.blt_eq] at passed
  obtain ⟨n,ok⟩ := passed
  simp only [shape,Bool.and_eq_true,Nat.beq_eq] at test
  obtain ⟨⟨len,good⟩,bal⟩ := test
  have uniq := (unique _ _ good).1
  obtain ⟨τ,r⟩ := chart n σ
  have E (i j) (hi : i<31) (hj : j<31) (e : addr h w i j=true) :
      A.Edge (vertex τ i) (vertex τ j) := by
    rw [(r i hi).2,(r j hj).2]
    exact ad _ _ (r i hi).1 (r j hj).1 e
  have indices (t) (ht : t ∈ faces h.code) : t.i<31 ∧ t.j<31 ∧ t.k<31 := by
    obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,_⟩,_⟩,_⟩ := ok t ht
    exact ⟨a,b,c⟩
  have hit (t) (ht : t ∈ faces h.code) : tile τ t ∈ A.tiles := by
    obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,x⟩,y⟩,z⟩ := ok t ht
    have u := E _ _ a b x
    have v := E _ _ b c y
    have w := E _ _ c a z
    exact g.geo.facial (CaseGeometry.triangle_in_faces A.mask_sym ⟨u.ne,v.ne,w.ne,u,v,w⟩)
  let score := fun s : Finset T31.Label => ∑ i ∈ s, (2:ℕ)^(τ.symm i).val
  have hash (t) (ht : t ∈ faces h.code) : score (tile τ t) = mark t := by
    obtain ⟨a,b,c⟩ := indices t ht
    obtain ⟨u,v,z⟩ := tile_ne A (hit t ht)
    simp only [score,Labels.tile,sum_insert (show vertex τ t.i ∉ {vertex τ t.j,vertex τ t.k} from
      by simp [u,v]),sum_insert (show vertex τ t.j ∉ ({vertex τ t.k} : Finset T31.Label)
      from by simp [z]),sum_singleton]
    simp only [vertex,Equiv.symm_apply_apply,mark]
    change 2^(t.i%31) + (2^(t.j%31) + 2^(t.k%31)) = _
    rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,add_assoc]
  refine ⟨τ,indices,?_,?_⟩
  · have no : ((faces h.code).map (tile τ)).Nodup := by
      apply List.Nodup.of_map score
      rw [List.map_map]
      have eq : List.map (score ∘ tile τ) (faces h.code) = List.map mark (faces h.code) := List.map_congr_left hash
      rw [eq]
      exact uniq
    refine (no.subperm ?_).perm_of_length_le ?_
    · intro t ht
      obtain ⟨s,m,rfl⟩ := List.mem_map.mp ht
      exact mem_toList.mpr (hit _ m)
    · rw [length_toList,List.length_map,len,g.tiles]
  · exact balance_of bal

variable {a : Advice} {m : Method} {out : ℕ → ℕ} {code : ℕ} {l : Batch}
    {Y : Config} {A : CaseGeometry.Faceted Y} {p : Plan} {s : Slice}
    {M : Hull27.Atlas} {t : Tables31}

theorem rapid (c : exports m a out l = true) (verified : l.all (quick a code) = true)
    (ok : s.keys.all shape = true)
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
  obtain ⟨τ,r⟩ := pictured g σ u (List.all_eq_true.mp ok _ n) (by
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
