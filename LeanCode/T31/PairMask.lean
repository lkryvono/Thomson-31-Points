module
public import T31.Certificates.Raw.Raw4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Finset Cert CaseGeometry
noncomputable section

def PairTest {Y : Config} (A : Faceted Y) :=
  ∀ i j, i ≠ j → ¬ A.Edge i j → (¬ ∃ k, A.Edge i k ∧ A.Edge j k) → 1.049 ≤ chord Y i j

variable {d : Data} {Y : Config} {A : Faceted Y}

theorem mask_flag (ht : topology d = true) (code : Matches A d)
    {i j : Label} (edge : A.Edge i j) : (mask d i).testBit j = true := by
  have ne := ((A.edge i j).mp edge).1
  unfold topology at ht
  simp only [Bool.and_eq_true] at ht
  have b := ht.1.1.2
  rcases lt_or_gt_of_ne ne with l|l
  · have t := forall_ok (forall_ok b j j.isLt) i l
    have u := unbind t
    have v := unbind u
    simp only [Bool.and_eq_true,beq_iff_eq] at v
    exact v.1.1.2.trans ((code i j ne).mpr edge)
  have t := forall_ok (forall_ok b i i.isLt) j l
  have u := unbind t
  have v := unbind u
  simp only [Bool.and_eq_true,beq_iff_eq] at v
  have h := (code i j ne).mpr edge
  rw [pid_swap] at h
  exact v.1.2.trans h

theorem no_common (ht : topology d = true) (code : Matches A d)
    {i j : Label} (clear : Nat.land (mask d i) (mask d j) = 0) : ¬∃ k, A.Edge i k ∧ A.Edge j k := by
  rintro ⟨k,left,right⟩
  have t := congrArg (fun m => Nat.testBit m k) clear
  change ((mask d i) &&& (mask d j)).testBit k = Nat.testBit 0 k at t
  simp only [Nat.testBit_and,mask_flag ht code left,mask_flag ht code right] at t
  simp at t

theorem pair_domain (hg : Ready31 A) (pt : PairTest A) (ht : topology d = true) (code : Matches A d)
    {n : Pair31} (h : n ∈ T31.Face.nonedges A) :
    (if roleP d n = 1 then 1.049 else 0.852) ≤ chord Y n.1 n.2 ∧ chord Y n.1 n.2 ≤ 2 := by
  obtain ⟨p,ne⟩ := (T31.Face.nonedge_mem A _).mp h
  have bound := T31.Face.nonedge_range A hg.geo h
  refine ⟨?_,bound.2⟩
  split
  · rename_i r
    have off : isEdge (roleP d n) = false := Bool.eq_false_iff.mpr (fun z => ne ((code _ _ p.ne).mp z))
    rcases role_trichotomy ht p off with q|⟨_,q⟩|⟨q,_⟩
    · omega
    · exact pt _ _ p.ne ne (no_common ht code q)
    omega
  have a := lt_of_not_ge (fun z => ne (hg.geo.contact _ _ p.ne z))
  linarith
end
end T31.One
