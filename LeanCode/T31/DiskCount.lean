module
public import T31.DiskFlow
public import T31.TileCount

@[expose] public section

/-! The union of the full stars of interior vertices has at most five
triangles, even without any hypothesis on the minimum degree. -/
namespace T31.Disk
open CaseGeometry Finset TileSum
noncomputable section

variable {Y : Config} (A : Faceted Y) {i j k v : Label} {e : TileSum.Pair}

def cells (i j k : Label) : Tiles := by
  classical exact A.tiles.filter fun t => ∃ v ∈ t, Inside Y i j k v

theorem mem {t : Tri} : t ∈ cells A i j k ↔ t ∈ A.tiles ∧ ∃ v ∈ t, Inside Y i j k v := by
  classical exact mem_filter

theorem star_sub (h : Inside Y i j k v) : A.star v ⊆ cells A i j k := by
  intro t ht
  obtain ⟨s,m⟩ := (A.mem_star ..).mp ht
  exact (mem A).mpr ⟨s,v,m,h⟩

theorem closure (hy : admissible Y) (cap : Cap Y 0.845) (cy : triangle A.mask i j k)
    {t : Tri} (ht : t ∈ cells A i j k) (hv : v ∈ t) (out : v ∉ ({i,j,k} : Tri)) :
    Inside Y i j k v := by
  obtain ⟨s,w,hw,h⟩ := (mem A).mp ht
  by_cases eq : w = v
  · exact eq ▸ h
  exact stays A hy cap cy h ((A.edge ..).mpr ⟨eq,t,s,hw,hv⟩) out

theorem tips_le (hy : admissible Y) (cap : Cap Y 0.845) (i j k : Label)
    (e : TileSum.Pair) (_ : e ∈ pairs) : (tips (cells A i j k) e).card ≤ 2 := by
  rcases (tips (cells A i j k) e).eq_empty_or_nonempty with h|⟨z,hz⟩
  · simp [h]
  have sub : tips (cells A i j k) e ⊆ A.tips e.1 e.2 :=
    fun z h => (A.mem_tips ..).mpr ((mem A).mp ((mem_tips ..).mp h)).1
  have t := (A.mem_tips ..).mp (sub hz)
  have ed : A.Edge e.1 e.2 := (A.edge ..).mpr ⟨(tile_ne A t).1,_,t,by simp,by simp⟩
  exact (card_le_card sub).trans (A.two_tiles hy (by norm_num) cap _ _ ed).le

theorem ends (hy : admissible Y) (cap : Cap Y 0.845) (cy : triangle A.mask i j k)
    (e : TileSum.Pair) (he : e ∈ singles (cells A i j k)) :
    e.1 ∈ ({i,j,k}:Tri) ∧ e.2 ∈ ({i,j,k}:Tri) := by
  have h := (mem_filter.mp he).2
  obtain ⟨z,hz⟩ := card_pos.mp (h.symm ▸ (by decide : 0 < 1))
  have s := (mem_tips ..).mp hz
  have t := ((mem A).mp s).1
  have ed : A.Edge e.1 e.2 := (A.edge ..).mpr ⟨(tile_ne A t).1,_,t,by simp,by simp⟩
  by_contra bad
  have sub : A.tips e.1 e.2 ⊆ tips (cells A i j k) e := by
    intro w hw
    apply (mem_tips ..).mpr
    apply (mem A).mpr
    refine ⟨(A.mem_tips ..).mp hw,?_⟩
    by_cases q : e.1 ∈ ({i,j,k}:Tri)
    · exact ⟨e.2,by simp,closure A hy cap cy s (by simp) (fun u => bad ⟨q,u⟩)⟩
    · exact ⟨e.1,by simp,closure A hy cap cy s (by simp) q⟩
  have l := card_le_card sub
  rw [h,show (A.tips e.1 e.2).card = 2 from A.two_tiles hy (by norm_num) cap _ _ ed] at l
  contradiction

theorem count (hy : admissible Y) (cap : Cap Y 0.845) (sep : Separated Y)
    (cy : triangle A.mask i j k) : (cells A i j k).card ≤ 5 := by
  obtain ⟨P⟩ := exists_plane A hy cap cy
  have th : ({i,j,k}:Tri).card = 3 :=
    card_eq_three.mpr ⟨i,j,k,cy.1,cy.2.2.1.symm,cy.2.1,rfl⟩
  have le := tips_le A hy cap i j k
  have bd := ends A hy cap cy
  refine few (fun _ ht => A.tile_card ((mem A).mp ht).1) le
    (singles_le th bd) P.cost ?_ ?_
  · intro x y z _ _ t
    have low (v : Label) (hv : v ∈ ({x,y,z}:Tri)) : 0.786 ≤ P.wt v := by
      by_cases q : v ∈ ({i,j,k}:Tri)
      · rw [P.at_boundary q];norm_num
      · exact weight A hy cap cy P (closure A hy cap cy t hv q)
    refine P.lower_cost (det_gt A hy cap sep ((mem A).mp t).1) (low x (by simp)) (low y (by simp))
      (low z (by simp)) ?_
    obtain ⟨v,hv,m⟩ := ((mem A).mp t).2
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact .inl m.1
    · exact .inr (.inl m.1)
    · exact .inr (.inr m.1)
  · intro e he
    split
    next h =>
      obtain ⟨a,b⟩ := bd e (mem_filter.mpr ⟨he,h⟩)
      obtain ⟨z,eq⟩ := card_eq_one.mp h
      rw [eq,sum_singleton]
      exact P.singleton a b z
    next h =>
      have l := le e he
      rcases (tips (cells A i j k) e).eq_empty_or_nonempty with eq|ne
      · simp [eq]
      have pos := card_pos.mpr ne
      obtain ⟨z,w,zw,eq⟩ := card_eq_two.mp (show (tips (cells A i j k) e).card = 2 by omega)
      have tile (v : Label) (m : v ∈ ({z,w} : Tri)) :=
        ((mem A).mp ((mem_tips (cells A i j k) e _).mp (eq.symm ▸ m))).1
      have u := tile z (by simp)
      have a := tile w (by simp)
      obtain ⟨xy,xz,yz⟩ := tile_ne A u
      obtain ⟨_,xw,yw⟩ := tile_ne A a
      rw [eq,sum_pair zw]
      exact P.cancel (A.opposite_sides hy (by norm_num) cap u a xy xz yz xw yw zw)
end
end T31.Disk

-- The local theorem audit includes private lemmas.
