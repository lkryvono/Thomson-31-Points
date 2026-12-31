module
public import T31.Binder4
public import T31.TreeSound4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Cert Finset CaseGeometry
noncomputable section

variable {d : Data} {Y : Config} {A : Faceted Y}

theorem role_edge {n : Pair31} (ht : topology d = true) (h : n.1 < n.2)
    (e : isEdge (roleP d n) = true) : sid d n < 87 ∧ ends d (sid d n) = n := by
  have he : sid d n < 87 := by
    unfold isEdge at e
    simp only [Bool.and_eq_true,Nat.ble_eq] at e
    unfold sid
    omega
  refine ⟨he,idP_inj (ends_info ht he).1 h ?_⟩
  have t := forall_ok (forall_ok (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).1).2 n.2 n.2.isLt) n.1 h
  have z := (Bool.and_eq_true_iff.mp (unbind (unbind t))).2
  unfold roleP idP at e
  rw [e,Bool.cond_true] at z
  obtain ⟨a,b⟩ := ends_eq ht he
  rw [idP,a,b]
  exact Nat.eq_of_beq_eq_true z

theorem ends_cover (ht : topology d = true) (hg : Ready31 A) (flags : ∀ i, i<87 → Opposite A d i) :
    (range 87).image (ends d) = A.edges := by
  have inj : Set.InjOn (ends d) (range 87) := by
    intro i hi j hj eq
    rw [← (ends_info ht (mem_range.mp hi)).2.2,← (ends_info ht (mem_range.mp hj)).2.2,eq]
  apply eq_of_subset_of_card_le _ (by rw [card_image_of_injOn inj,card_range,hg.edges])
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨_,_,_,a,_⟩ := flags i (mem_range.mp hi)
  exact (T31.Face.edge_mem A _).mpr ⟨(ends_info ht (mem_range.mp hi)).1,Faceted.on_edge a⟩

theorem match_of_end (ht : topology d = true) (hg : Ready31 A) (flags : ∀ i, i<87 → Opposite A d i)
    (n : Pair31) (h : n.1 < n.2) : isEdge (roleP d n) = true ↔ A.Edge n.1 n.2 := by
  constructor
  · intro l
    obtain ⟨j,u⟩ := role_edge ht h l
    have mem : n ∈ A.edges := by rw [← ends_cover ht hg flags];exact mem_image.mpr ⟨_,mem_range.mpr j,u⟩
    exact ((T31.Face.edge_mem A _).mp mem).2
  intro t
  have m := (T31.Face.edge_mem A n).mpr ⟨h,t⟩
  rw [← ends_cover ht hg flags] at m
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  have k := mem_range.mp hi
  rw [(ends_info ht k).2.1,isEdge,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]
  omega

theorem hasCode_of_flags (ht : topology d = true) (hg : Ready31 A)
    (flags : ∀ i, i<87 → Opposite A d i) : HasCode A d := by
  refine ⟨?_,flags⟩
  intro i j ij
  rcases lt_or_gt_of_ne ij with h|h
  · exact match_of_end ht hg flags (i,j) h
  rw [pid_swap]
  exact (match_of_end ht hg flags (j,i) h).trans ⟨fun t => t.rev,fun t => t.rev⟩

def lengths (e : ℕ) (Y : Config) (σ : Equiv.Perm Label) (i : Net.E) :=
  chord Y (σ (Net.endV e i 0)) (σ (Net.endV e i 1)) * scale

theorem inside_box (ht : topology d = true)
    (inside : ∀ i, i<87 → (lo d i:ℝ) ≤ chord Y (ends d i).1 (ends d i).2 * scale ∧
       chord Y (ends d i).1 (ends d i).2 * scale ≤ hi d i) : Box Y d := by
  have sub (n : Pair31) (h : n.1<n.2) (e : ℕ) (r : roleP d n = e) (b : isEdge e = true) :
      (lo d (e-2):ℝ)/scale ≤ chord Y n.1 n.2 ∧ chord Y n.1 n.2 ≤ (hi d (e-2):ℝ)/scale := by
    subst e
    obtain ⟨k,u⟩ := role_edge ht h b
    have a := inside _ k
    rw [u] at a
    exact ⟨(div_le_iff₀ scale_pos).mpr a.1,(le_div_iff₀ scale_pos).mpr a.2⟩
  intro i j ij e r b
  rcases lt_or_gt_of_ne ij with h|h
  · exact sub (i,j) h e r b
  rw [pid_swap] at r
  rw [show chord Y i j = chord Y j i from norm_sub_rev ..]
  exact sub (j,i) h e r b

end
end T31.One
