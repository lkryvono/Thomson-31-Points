module
public import T31.R6.ActualRun
public import T31.OptEdges
public import T31.X3Route

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Exit
open Labels Search Search.Packed Search.Surface Assembly Finset
noncomputable section

/-- A terminal uses one packed byte per vertex in each direction and the
205-byte rotation code in the numbering of the final witness. -/
structure Hit where
  code : ℕ
  forth : ℕ
  back : ℕ

def get (p x : ℕ) := (p >>> (8*x)) % 256
def names (h : Hit) :=
  (List.range 31).all fun i => Nat.blt (get h.forth i) 31 &&
    Nat.beq (get h.back (get h.forth i)) i

def addr (h : Hit) (w : ℕ → ℕ → Bool) (x y : ℕ) :=
  w (get h.forth x) (get h.forth y)
def face (h : Hit) (w : ℕ → ℕ → Bool) (t : Trio) :=
  Nat.blt t.i 31 && Nat.blt t.j 31 && Nat.blt t.k 31 &&
    addr h w t.i t.j && addr h w t.j t.k && addr h w t.k t.i
def mark (t : Trio) := 2^t.i + 2^t.j + 2^t.k
abbrev Arrow := ℕ × ℕ
def merge : ℕ → List Arrow → List Arrow → List Arrow
 | 0,l,r => l++r
 | _+1,[],r => r
 | _+1,l,[] => l
 | n+1,x::l,y::r =>
   bif Nat.ble (32*x.1+x.2) (32*y.1+y.2) then x :: merge n l (y::r)
   else y :: merge n (x::l) r
theorem merge_perm (n : ℕ) (l r : List Arrow) : (merge n l r).Perm (l++r) := by
  induction n generalizing l r with
  | zero => simp [merge]
  | succ n ih =>
    cases l with
    | nil => simp [merge]
    | cons x l =>
      cases r with
      | nil => simp [merge]
      | cons y r =>
        rw [merge]
        cases Nat.ble (32*x.1+x.2) (32*y.1+y.2)
        · exact ((ih (x::l) r).cons y).trans List.perm_middle.symm
        · exact (ih l (y::r)).cons x

def level : List (List Arrow) → List (List Arrow)
 | [] => []
 | [x] => [x]
 | x::y::xs => merge 174 x y :: level xs
theorem level_perm : ∀ l, (level l).flatten.Perm l.flatten
 | [] => .refl _
 | [_] => .refl _
 | x::y::xs => by
   simp only [level,List.flatten_cons]
   rw [← List.append_assoc]
   exact (merge_perm 174 x y).append (level_perm xs)
def rounds : ℕ → List (List Arrow) → List Arrow
 | 0,l => l.flatten
 | n+1,l => rounds n (level l)
theorem rounds_perm (n : ℕ) (l : List (List Arrow)) : (rounds n l).Perm l.flatten := by
  induction n generalizing l with
  | zero => exact .refl _
  | succ n ih => exact (ih _).trans (level_perm l)
def sortD (l : List Arrow) := rounds 8 (l.map (fun x => [x]))
theorem sort_perm (l : List Arrow) : (sortD l).Perm l := by
  have p := rounds_perm 8 (l.map (fun x => [x]))
  have q : (l.map (fun x => [x])).flatten=l := by clear p; induction l <;> simp_all
  rw [q] at p
  exact p
def check (w : ℕ → ℕ → Bool) (h : Hit) :=
  let v := faces h.code
  let d := darts h.code
  names h && Nat.beq v.length 58 && v.all (face h w) &&
    decide (v.map mark).Nodup && (sortD (d.map Prod.swap) == sortD d)

variable {h : Hit} {w : ℕ → ℕ → Bool} {Y : Config} {A : CaseGeometry.Faceted Y}
theorem chart (n : names h = true) (σ : Chart) :
    ∃ τ : Numbering, ∀ i<31, get h.forth i<31 ∧ vertex τ i = pt σ (get h.forth i) := by
  simp only [names,List.all_eq_true,List.mem_range,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at n
  let f : T31.Label → T31.Label := fun i => pt σ (get h.forth i.val)
  have inj : Function.Injective f := by
    intro x y e
    have q := pt_inj (n _ x.isLt).1 (n _ y.isLt).1 (σ:=σ) e
    exact Fin.ext ((n _ x.isLt).2.symm.trans ((congrArg (get h.back) q).trans (n _ y.isLt).2))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),fun i hi => ⟨(n i hi).1,?_⟩⟩
  change pt σ (get h.forth (i%31)) = _
  rw [Nat.mod_eq_of_lt hi]

theorem realized (g : Ready31 A) (σ : Chart) (passed : check w h = true)
    (ad : ∀ i j, i<31 → j<31 → w i j=true → A.Edge (pt σ i) (pt σ j)) :
    ∃ τ : Numbering, Labels.Realizes A τ h.code := by
  simp only [check,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true,face,Nat.blt_eq,
    decide_eq_true_eq,beq_iff_eq] at passed
  obtain ⟨⟨⟨⟨n,len⟩,ok⟩,uniq⟩,bal⟩ := passed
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
    simp only [score,tile,sum_insert (show vertex τ t.i ∉ {vertex τ t.j,vertex τ t.k} from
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
  · have x := sort_perm ((darts h.code).map Prod.swap)
    rw [bal] at x
    exact x.symm.trans (sort_perm _)
end
end T31.Exit

-- The local theorem audit includes private lemmas.
