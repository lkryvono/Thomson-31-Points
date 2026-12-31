module
public import T31.TreeLink4
public import T31.LabelMap

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Cert Finset CaseGeometry
noncomputable section

open Cert.Net (E endV unordered Carries Inside)
open Labels (Trio Numbering)
variable {Y : Config} {A : Faceted Y}

def atTile (a b c : Label) (t : Trio) :=
  let v := Fin.ofNat 31 t.i
  let w := Fin.ofNat 31 t.j
  let z := Fin.ofNat 31 t.k
  ((v == a) && unordered w z b c) || ((v == b) && unordered w z a c) || ((v == c) && unordered w z a b)
def labelsFit (s e root : ℕ) :=
  Cert.Net.test fun i : E =>
    let a := endV e i 0
    let b := endV e i 1
    let c := endV e i 2
    let d := endV e i 3
    decide (c ≠ d) && (Labels.faces s).any (atTile a b c) && (Labels.faces s).any (atTile a b d) &&
     decide (Net.lo root i ≤ 51900000000) && decide (106230000000 ≤ Net.hi root i)

theorem swap_tiles {i j a b : Label} (σ : Numbering) (t : unordered i j a b = true) :
    ({σ i,σ j}:Finset Label) = {σ a,σ b} := by
  rcases (swap_iff ..).mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  rw [pair_comm]

theorem tile_of_fit {a b c : Label} {t : Trio} (σ : Numbering) (h : atTile a b c t = true) :
    Labels.tile σ t = {σ a,σ b,σ c} := by
  simp only [atTile,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  unfold Labels.tile Labels.vertex
  rcases h with (⟨e,u⟩|⟨e,u⟩)|⟨e,u⟩
  · rw [e,swap_tiles σ u]
  · rw [e,swap_tiles σ u,insert_comm (σ b) (σ a)]
  rw [e,swap_tiles σ u,insert_comm (σ c) (σ a),pair_comm (σ c) (σ b)]

theorem tile_s {σ : Numbering} {s : ℕ} (a : Labels.Realizes A σ s) {x y z : Label}
    (t : (Labels.faces s).any (atTile x y z) = true) : {σ x,σ y,σ z} ∈ A.tiles := by
  obtain ⟨q,h,e⟩ := List.any_eq_true.mp t
  rw [← tile_of_fit σ e]
  exact a.tile_mem h

theorem root_face {σ : Numbering} {s e root : ℕ} (g : Ready31 A) (a : Labels.Realizes A σ s)
    (t : labelsFit s e root = true) :
    IsRoot A σ e ∧ Inside root (lengths e Y σ) := by
  have data (i : E) := Net.test_ok t i
  simp only [Bool.and_eq_true,decide_eq_true_eq] at data
  have ok : IsRoot A σ e := by
    intro i
    obtain ⟨⟨⟨⟨ne,u⟩,v⟩,_⟩,_⟩ := data i
    exact ⟨σ.injective.ne ne,tile_s a u,tile_s a v⟩
  refine ⟨ok,?_⟩
  intro i
  obtain ⟨⟨_,l⟩,h⟩ := data i
  have edge := Faceted.on_edge (ok i).2.1
  have lo : (Net.lo root i:ℝ) ≤ 51900000000 := by exact_mod_cast l
  have hi : (106230000000:ℝ) ≤ Net.hi root i := by exact_mod_cast h
  unfold lengths scale
  constructor
  · apply le_trans lo
    linarith only [g.geo.sep _ _ edge.ne]
  apply le_trans _ hi
  linarith only [g.geo.short _ _ edge]

theorem to_stamp {σ : Numbering} {s e root : ℕ} {lib : List Stamp} {j : Cert.Net.Inv} {derives : List (ℕ × Cut)}
    (g : Ready31 A) (a : Labels.Realizes A σ s) (t : labelsFit s e root = true)
    (c : Net.proveAll j e root lib derives = true) :
    ∃ z ∈ lib, ∃ ρ : Numbering, IsRoot A ρ z.e ∧ Inside z.b (lengths z.e Y ρ) := by
  obtain ⟨r,u⟩ := root_face g a t
  obtain ⟨z,h,v,m,q,l⟩ := Net.cover_sound c u
  obtain ⟨b,eq⟩ := re_root r q
  exact ⟨z,h,v.symm.trans σ,b,by rw [eq]; exact l⟩

end
end T31.One
