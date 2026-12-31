module
public import T31.LaneSupport
public import T31.Bridge4

@[expose] public section

/-! Side order at the endpoint of the checker. Darts alternate their
choice of third vertex and their orientation. -/
namespace T31.One.Lane
open Face CaseGeometry CaseGeometry.Faceted Cert
noncomputable section
set_option maxHeartbeats 650000

variable {Y : Config} {A : Faceted Y} {d : Data} {q : B4.Pack}

def vtx (d : Data) (n i : ℕ) : Label := Fin.ofNat 31 (orient d n i)

theorem dart_values (d : Data) (n : ℕ) (Y : Config) :
    sideR Y d n = chord Y (vtx d n 0) (vtx d n 1) ∧ thirdD d n = vtx d n 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · simp only [sideR,ends,thirdD,labelAt,vtx,orient,show Nat.mod n 2 = 0 from h,h,if_true]
    exact ⟨rfl,rfl⟩
  · simp only [sideR,ends,thirdD,labelAt,vtx,orient,show Nat.mod n 2 = 1 from h,h,one_ne_zero,if_false]
    exact ⟨Labels.rev ..,rfl⟩

theorem dart_tile (code : HasCode A d) {n : ℕ} (a : n < 174) :
    {vtx d n 0,vtx d n 1,vtx d n 2} ∈ A.tiles := by
  obtain ⟨_,_,_,left,right⟩ := code.flags (n/2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · simp only [vtx,orient,show Nat.mod n 2 = 0 from h]
    exact left
  · simp only [vtx,orient,show Nat.mod n 2 = 1 from h]
    rw [Finset.insert_comm]
    exact right

theorem oriented_triangle (code : HasCode A d) (ht : topology d = true)
    {i : ℕ} (hi : i<58) :
    ∃ a b c : Label, {a,b,c} ∈ A.tiles ∧ sideR Y d (dir d i 0) = chord Y a b ∧
      sideR Y d (dir d i 1) = chord Y b c ∧ sideR Y d (dir d i 2) = chord Y c a := by
  obtain ⟨t,u,v⟩ := cyclic_dir ht hi
  obtain ⟨ht0,ab,bc⟩ := cyc_info t
  refine ⟨_,_,_,dart_tile code ht0,(dart_values _ _ _).1,?_,?_⟩
  · rw [(dart_values ..).1]
    unfold vtx
    rw [ab,bc]
  · rw [(dart_values ..).1]
    unfold vtx
    rw [bc,(cyc_info u).2.1,(cyc_info v).2.1]

theorem real_domain (g : Ready31 A) {i j k : Label} (t : {i,j,k} ∈ A.tiles) :
    P16.Domain (chord Y j k) (chord Y k i) (chord Y i j) := by
  have ran {u v : Label} (e : A.Edge u v) : chord Y u v ∈ Set.Icc (0.519:ℝ) 1.0623 :=
    ⟨(g.geo.sep _ _ e.ne).le,(g.geo.short _ _ e).le⟩
  refine ⟨ran (on_edge'' t),ran (on_edge' t).rev,ran (on_edge t),?_,?_⟩
  · rcases g.short i j k t with h|h|h
    · exact .inr (.inr h.le)
    · exact .inl h.le
    · exact .inr (.inl h.le)
  · rw [Labels.rev Y k i,Labels.dot_chord g.geo.admiss,Labels.dot_chord g.geo.admiss,
      Labels.dot_chord g.geo.admiss]
    obtain ⟨n,d,hn,lo,on,_⟩ := A.tile_plane g.geo.cap t
    exact PhysicalFace.support_from_plane _ _ _ _ hn (g.geo.admiss.2 i) (g.geo.admiss.2 j)
      (g.geo.admiss.2 k) (g.geo.admiss.1.ne (tile_ne A t).1) (on i (by simp)) (on j (by simp))
      (on k (by simp)) (by norm_num) lo.le (by norm_num)

theorem xyz_domain (g : Ready31 A) (code : HasCode A q.r.d) (ht : topology q.r.d = true)
    {i : ℕ} (hi : i<58) :
    P16.Domain (xyz q Y i 0) (xyz q Y i 1) (xyz q Y i 2) := by
  obtain ⟨a,b,c,t,x,y,z⟩ := oriented_triangle code ht hi
  unfold xyz
  rw [x,y,z]
  apply real_domain g
  rw [show ({c,a,b} : Finset Label) = {a,b,c} by ext; simp; tauto]
  exact t

theorem xyz_support (g : Ready31 A) (code : HasCode A q.r.d) (ht : topology q.r.d = true)
    {i : ℕ} (hi : i<58) :
    0 ≤ slack (xyz q Y i 0) (xyz q Y i 1) (xyz q Y i 2) ∧
    0 < detR (xyz q Y i 0) (xyz q Y i 1) (xyz q Y i 2) := by
  have h := support_det (xyz_domain g code ht hi)
  exact ⟨h.1,h.2.2⟩
end
end T31.One.Lane

-- The local theorem audit includes private lemmas.
