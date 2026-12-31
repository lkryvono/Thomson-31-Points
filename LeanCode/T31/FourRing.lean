module
public import T31.FourLink

@[expose] public section

namespace T31.CaseGeometry.Faceted
open Finset
noncomputable section
variable {Y : Config} (A : Faceted Y) {i j : Label}

/-- The internal edge is ij, its tips are k,l and the boundary order is
k,u,l,v. All four missing edges in the six-point induced graph are explicit. -/
structure FourRing (i j : Label) where
  k : Label
  l : Label
  u : Label
  v : Label
  ij : A.Edge i j
  ik : A.Edge i k
  il : A.Edge i l
  jk : A.Edge j k
  jl : A.Edge j l
  iu : A.Edge i u
  jv : A.Edge j v
  ku : A.Edge k u
  kv : A.Edge k v
  lu : A.Edge l u
  lv : A.Edge l v
  kl : k ≠ l
  uv : u ≠ v
  iv : i ≠ v
  ju : j ≠ u
  nkl : ¬ A.Edge k l
  nuv : ¬ A.Edge u v
  niv : ¬ A.Edge i v
  nju : ¬ A.Edge j u

theorem ring_of_four (hy : admissible Y) (cap : Cap Y 0.845) (fac : faces A.mask ⊆ A.tiles)
    (ij : A.Edge i j) (di : (A.neighbors i).card = 4) (dj : (A.neighbors j).card = 4) :
    Nonempty (A.FourRing i j) := by
  obtain ⟨k,l,kl,tips⟩ := card_eq_two.mp
    (show (A.tips i j).card = 2 from A.two_tiles hy (by norm_num) cap i j ij)
  have kt := (A.mem_tips i j k).mp (by rw [tips];simp)
  have lt := (A.mem_tips i j l).mp (by rw [tips];simp)
  have ik := on_edge' kt
  have jk := on_edge'' kt
  have il := on_edge' lt
  have jl := on_edge'' lt
  have nkl := opposite_nonedge hy cap A fac kl kt lt
  obtain ⟨u,iu,nju,ku,lu,ju⟩ := A.four_link hy cap fac di ij ik jk il jl kl nkl
  obtain ⟨v,jv,niv,kv,lv,iv⟩ := A.four_link hy cap fac dj ij.rev jk ik jl il kl nkl
  have uv : u ≠ v := fun h => nju (h ▸ jv)
  refine ⟨k,l,u,v,ij,ik,il,jk,jl,iu,jv,ku,kv,lu,lv,kl,uv,iv,ju,nkl,?_,niv,nju⟩
  intro adj
  let S : Finset Label := {i,j,k,l,u,v}
  have six : S.card = 6 := by
    simp [S,ij.ne,ik.ne,il.ne,iu.ne,iv,jk.ne,jl.ne,ju,jv.ne,kl,ku.ne,kv.ne,lu.ne,lv.ne,uv]
  have claim {x a b c d : Label} (xa : A.Edge x a) (xb : A.Edge x b)
      (xc : A.Edge x c) (xd : A.Edge x d)
      (s : ({a,b,c,d}:Finset Label) ⊆ S) (h : ({a,b,c,d}:Finset Label).card = 4) :
      4 ≤ (S ∩ A.neighbors x).card := by
    rw [← h]
    apply card_le_card
    intro z hz
    refine mem_inter.mpr ⟨s hz,?_⟩
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact xa.member
    · exact xb.member
    · exact xc.member
    · exact xd.member
  apply A.no_dense_six hy cap fac S six
  intro z hz
  simp only [S,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact claim ij ik il iu (by intro t h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl <;> simp [S]) (by simp [jk.ne,jl.ne,ju,kl,ku.ne,lu.ne])
  · exact claim ij.rev jk jl jv (by intro t h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl <;> simp [S]) (by simp [ik.ne,il.ne,iv,kl,kv.ne,lv.ne])
  · exact claim ik.rev jk.rev ku kv (by intro t h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl <;> simp [S]) (by simp [ij.ne,iu.ne,iv,ju,jv.ne,uv])
  · exact claim il.rev jl.rev lu lv (by intro t h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl <;> simp [S]) (by simp [ij.ne,iu.ne,iv,ju,jv.ne,uv])
  · exact claim iu.rev ku.rev lu.rev adj (by intro t h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl <;> simp [S]) (by simp [ik.ne,il.ne,iv,kl,kv.ne,lv.ne])
  · exact claim jv.rev kv.rev lv.rev adj.rev (by intro t h; simp only [mem_insert,mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl <;> simp [S]) (by simp [jk.ne,jl.ne,ju,kl,ku.ne,lu.ne])
end
end T31.CaseGeometry.Faceted

-- The local theorem audit includes private lemmas.
