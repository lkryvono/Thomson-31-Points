module
meta import T31Reader
public import T31.GeoChart
public import T31.R6.Wheel

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed CaseGeometry
open scoped Classical
noncomputable section

structure Tour (A : Hull27.Atlas) (seed : Hull27.Label) (n : ℕ) (u : ℕ → Hull27.Label) : Prop where
  size : (A.nbr seed).card=n
  face : ∀ i, i<n → A.Tri (u i) seed (u ((i+1)%n))
  distinct : ∀ i j, i<n → j<n → u i=u j → i=j

variable {Y : Config} {B : Faceted Y} {t : Tables31}

theorem fromReady (g : Ready31 B)
    (up : ∀ i, Assembly.deg B i ≤ 8) (one : (Assembly.eight B).card ≤ 1)
    (counts : ∀ j, 4≤j → j≤8 → count B.atlas j=classCount t j) :
    Ground B.atlas t := by
  refine ⟨g.sphere,B.pure_atlas g.geo.admiss (by norm_num) g.geo.cap g.geo.facial,
    ?_,?_,?_,counts⟩
  · have eq : relation B.atlas = adjacent B.mask := funext (fun x => funext (B.atlas_edges x))
    rw [eq]
    exact B.connected_graph g.geo.admiss (by norm_num) g.geo.cap
  · intro j
    rw [B.nbr_eq]
    exact up j
  · have eq : t.d8=count B.atlas 8 := (counts 8 (by decide) (by decide)).symm
    rw [eq]
    have e : count B.atlas 8=(Assembly.eight B).card := by
      unfold count
      apply congrArg Finset.card
      ext x
      rw [Assembly.eight,Finset.mem_filter,Finset.mem_filter,B.nbr_eq]
      rfl
    rw [e];exact one

theorem tourOfReady (g : Ready31 B) (i : Hull27.Label) :
    ∃ u, Tour B.atlas i (Assembly.deg B i) u := by
  obtain ⟨u,h⟩ := Rims.wheel_exists g i
  refine ⟨u,congrArg Finset.card (B.nbr_eq i),?_,?_⟩
  · intro j _
    rw [h.wrap]
    have pure := B.pure_atlas g.geo.admiss (by norm_num) g.geo.cap g.geo.facial
    obtain ⟨w,tr⟩ := pure _ _ (g.sphere.rev (h.edge j))
    rwa [←h.next j,tr.a.next]
  · intro j k hj hk eq
    exact h.inj (mem_range.mpr hj) (mem_range.mpr hk) eq

end
end T31.Search.Surface
