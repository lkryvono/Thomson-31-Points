module
public import T31.QuadParts

@[expose] public section
noncomputable section
namespace T31.Quad
open Finset Face CaseGeometry CaseGeometry.Faceted CaseGeometry.Faceted.FourRing
variable {Y : Config} {A : Faceted Y} {i j : Label} (R : A.FourRing i j) {f : E → Tri}
theorem unique_back (g : Geometry A) (p : R.Patch f)
    {t : Tri} (ht : t ∈ A.tiles) (ni : i ∉ t) (nj : j ∉ t)
    {x y : Label} (hr : (x,y) ∈ R.rim) (a : x ∈ t) (b : y ∈ t) : t = f (x,y) := by
  have ft : {x,y,R.tip y} ∈ A.tiles := R.front_tile g.facial hr
  have h := p.at_edge _ hr
  have ne (s : Tri) (si : i ∉ s) (sj : j ∉ s) : R.front (x,y) ≠ s := by
    intro eq
    have q := R.on_front hr
    rw [eq] at q
    tauto
  have neq := ne _ h.2.2.2.1 h.2.2.2.2
  have eq : ({R.front (x,y),f (x,y)} : Finset Tri) = A.star x ∩ A.star y := by
    apply eq_of_subset_of_card_le
    · simp [subset_iff,mem_star,FourRing.front,ft,h.1,show x ∈ f (x,y) from h.2.1,show y ∈ f (x,y) from h.2.2.1]
    rw [A.star_inter g.admiss (by norm_num) g.cap (on_edge ft),card_pair neq]
  have m : t ∈ A.star x ∩ A.star y := by simp [mem_star,ht,a,b]
  rw [← eq,mem_insert,mem_singleton] at m
  exact m.resolve_left (ne _ ni nj).symm

theorem no_mark {t : Tri} (ni : i ∉ t) (nj : j ∉ t) {x : Label} (hx : x ∈ t) :
    ¬ mark i j x := by rintro (rfl|rfl) <;> contradiction

theorem inj_back (p : R.Patch f) : Set.InjOn f ↑R.rim :=
  R.injective _ (fun e he => ⟨(p.at_edge e he).1,(p.at_edge e he).2.1,(p.at_edge e he).2.2.1⟩)

theorem behind (H : Proof) (g : Geometry A) (p : R.Patch f) {x y : Label} (hr : (x,y) ∈ R.rim) :
    rd kind3.L - transfer Y x y ≤ billR R (f (x,y)) := by
  obtain ⟨ht,a,b,ni,nj⟩ := p.at_edge _ hr
  have ft : {x,y,R.tip y} ∈ A.tiles := R.front_tile g.facial hr
  obtain ⟨z,xz,yz,eq⟩ := third_of_tile (A.tile_card ht) (tile_ne A ft).1 a b
  have hz : z ∈ f (x,y) := by rw [eq];simp
  have mx := no_mark ni nj a
  have my := no_mark ni nj b
  have mz := no_mark ni nj hz
  have nt (u v : Label) (hu : u ∈ f (x,y)) (hv : v ∈ f (x,y)) (nz : u=z ∨ v=z) :
      ¬ rimEdge R u v := by
    have e (a b : Label) (ha : a ∈ f (x,y)) (hb : b ∈ f (x,y)) (hr' : (a,b) ∈ R.rim) :
        a = x ∧ b = y := by
      have := inj_back R p hr hr' (unique_back R g p ht ni nj hr' ha hb)
      exact Prod.mk.inj this.symm
    rintro (h|h)
    · obtain ⟨rfl,rfl⟩ := e _ _ hu hv h
      exact nz.elim xz yz
    · obtain ⟨rfl,rfl⟩ := e _ _ hv hu h
      exact nz.elim yz xz
  have ht' : {x,y,z} ∈ A.tiles := eq ▸ ht
  have h := lower2 H H.back rfl rfl (feasible g ht')
  simp only [total,kind3] at h
  rw [outer_side R g.admiss mx my mz (nt _ _ b hz (.inr rfl)),
    outer_side R g.admiss my mz mx (nt _ _ hz a (.inl rfl)),
    back_side R g.admiss mz mx my (.inl hr)] at h
  rw [eq,bill_tile R ht']
  unfold inc at h
  simp only [kind3]
  linarith

theorem usual (H : Proof) (g : Geometry A) (p : R.Patch f)
    {t : Tri} (ht : t ∈ ordinary A i j (R.rim.image f)) : rd kind2.L ≤ billR R t := by
  simp only [ordinary,inside,mem_sdiff,mem_union,mem_star] at ht
  have atile := ht.1.1
  have ni : i ∉ t := by tauto
  have nj : j ∉ t := by tauto
  have out {u v : Label} (hu : u ∈ t) (hv : v ∈ t) : ¬ rimEdge R u v := by
    rintro (he|he)
    · exact ht.2 (mem_image.mpr ⟨_,he,(unique_back R g p atile ni nj he hu hv).symm⟩)
    · exact ht.2 (mem_image.mpr ⟨_,he,(unique_back R g p atile ni nj he hv hu).symm⟩)
  obtain ⟨x,y,z,_,_,_,rfl⟩ := card_eq_three.mp (A.tile_card atile)
  have a : x ∈ ({x,y,z}:Tri) := by simp
  have b : y ∈ ({x,y,z}:Tri) := by simp
  have c : z ∈ ({x,y,z}:Tri) := by simp
  have mx := no_mark ni nj a
  have my := no_mark ni nj b
  have mz := no_mark ni nj c
  have h := lower3 H (feasible g atile)
  simp only [total,kind2] at h
  rw [outer_side R g.admiss mx my mz (out b c),outer_side R g.admiss my mz mx (out c a),
    outer_side R g.admiss mz mx my (out a b)] at h
  rw [bill_tile R atile]
  exact h
end T31.Quad

-- The local theorem audit includes private lemmas.
