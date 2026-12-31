module
meta import T31Reader
public import T31.GeoRim

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

def WheelV (n i : ℕ) := 0 < i ∧ i ≤ n
def succV (n i : ℕ) := if i=n then 1 else i+1
def wheelDart (n i j : ℕ) :=
  i=0 ∧ WheelV n j ∨ WheelV n i ∧ j=0 ∨ WheelV n j ∧ i=succV n j
def wheelAdj (n i j : ℕ) := wheelDart n i j ∨ wheelDart n j i
def wheelHole (n k j : ℕ) := k=0 ∧ WheelV n j
def initialDegree (n j : ℕ) :=
  ((List.range (n+1)).filter (fun k => decide (wheelAdj n j k))).length
def initialLab (T : Target) (n i : ℕ) := if i<n+1 then T.deg i else 0
def initial (T : Target) (t : Tables31) (n : ℕ) : View :=
  ⟨n+1,wheelDart n,wheelHole n,initialDegree n,initialLab T n,initialLab T n,
    belowQuota t (initialLab T n) (n+1)⟩

variable {i j k n : ℕ} {T : Target} {t : Tables31}
theorem slotStep (k b i j : ℕ) :
    (i,j)∈steps k (List.range' (k+1) b) 1 ↔ k ≤ i ∧ i ≤ k+b ∧ j=succV (k+b) i := by
  induction b generalizing k with
  | zero =>
    simp [steps,succV]
    split <;> omega
  | succ b ih =>
    change (i,j) ∈ (k,k+1)::steps (k+1) (List.range' (k+1+1) b) 1 ↔ _
    rw [List.mem_cons,Prod.mk.injEq,ih]
    unfold succV
    split_ifs <;> omega

theorem slotRing (n i j : ℕ) :
    (i,j)∈ring (List.range' 1 n) ↔ WheelV n i ∧ j=succV n i := by
  cases n with
  | zero => simp [ring,WheelV];omega
  | succ n =>
    change (i,j)∈steps 1 (List.range' (1+1) n) 1 ↔ _
    rw [slotStep,Nat.add_comm 1 n]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩

theorem WheelV.succ (q : WheelV n i) : WheelV n (succV n i) := by
  unfold WheelV succV at *
  split <;> omega
theorem WheelV.diff (_q : WheelV n i) (lo : 4 ≤ n) : succV n i≠i := by
  unfold WheelV succV at *
  split <;> omega
theorem WheelV.turn (_q : WheelV n i) (lo : 4 ≤ n) : succV n (succV n i)≠i := by
  unfold WheelV succV at *
  split_ifs <;> omega

theorem wheelRim (lo : 4 ≤ n) (i j) :
    rim (initial T t n) i j ↔ WheelV n i ∧ j=succV n i := by
  change wheelDart n j i ∧ ¬wheelDart n i j ↔ _
  constructor
  · rintro ⟨u|u|u,b⟩
    · exact (b (.inr (.inl u.symm))).elim
    · exact (b (.inl u.symm)).elim
    exact u
  · rintro ⟨p,rfl⟩
    refine ⟨.inr (.inr ⟨p,rfl⟩),?_⟩
    rintro (q|q|q)
    · exact (ne_of_gt p.1) q.1
    · exact (ne_of_gt p.succ.1) q.2
    exact p.turn lo q.2.symm

theorem wheelRings (T : Target) (t : Tables31) (lo : 4 ≤ n) : Rings (initial T t n) := by
  have act (j) : (initial T t n).hole 0 j ↔ WheelV n j := and_iff_right rfl
  constructor
  · intro k
    by_cases q : k=0
    · subst k
      refine ⟨List.range' 1 n,?_,?_,?_⟩
      · rw [List.range'_eq_map_range]
        exact List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)
      · intro j
        rw [act,List.mem_range']
        unfold WheelV
        constructor
        · intro e; exact ⟨j-1,by omega,by omega⟩
        · rintro ⟨i,u,e⟩;omega
      · intro i j
        rw [slotRing,act,act,wheelRim lo]
        exact ⟨fun p => ⟨p.1,p.2.symm ▸ p.1.succ,p⟩,fun p => p.2.2⟩
    · exact ⟨[],.nil,fun j => by simp [initial,wheelHole,q],fun i j => by simp [ring,initial,wheelHole,q]⟩
  · intro i j p
    obtain ⟨h,rfl⟩ := (wheelRim lo i j).mp p
    exact ⟨0,⟨rfl,h⟩,⟨rfl,h.succ⟩⟩
  · intro k m i j ne ki mi _ _
    exact (ne (ki.1.trans mi.1.symm)).elim
  · refine ⟨1,by decide,fun k => ?_⟩
    constructor
    · rintro ⟨j,p⟩
      exact Nat.lt_one_iff.mpr p.1
    · intro e;exact ⟨1,by omega,by decide,by omega⟩

theorem wheelDom (p : wheelDart n i j) : i<n+1 ∧ j<n+1 := by
  unfold wheelDart WheelV succV at p
  split at p <;> omega

theorem wheelNeigh (lo : 4 ≤ n) (hi : i<n+1) :
    ∃ a b, a≠b ∧ wheelAdj n i a ∧ wheelAdj n i b := by
  by_cases q : i=0
  · subst i
    exact ⟨1,2,by decide,.inl (.inl ⟨rfl,by decide,by omega⟩),.inl (.inl ⟨rfl,by decide,by omega⟩)⟩
  have s : WheelV n i := ⟨by omega,by omega⟩
  exact ⟨0,succV n i,ne_of_lt s.succ.1,.inl (.inr (.inl ⟨s,rfl⟩)),.inr (.inr (.inr ⟨s,rfl⟩))⟩

theorem wheelVisible (T : Target) (t : Tables31) (lo : 4 ≤ n) : Visible (initial T t n) := by
  intro i
  constructor
  · intro p
    obtain ⟨a,_,_,e,_⟩ := wheelNeigh lo p
    exact ⟨a,e⟩
  · rintro ⟨j,e|e⟩
    · exact (wheelDom e).1
    · exact (wheelDom e).2

theorem wheelCard (i n : ℕ) : Card (wheelAdj n i) (initialDegree n i) := by
  refine ⟨(List.range (n+1)).filter (fun k => decide (wheelAdj n i k)),
    List.nodup_range.filter _,?_,rfl⟩
  intro j
  rw [List.mem_filter,List.mem_range,decide_eq_true_iff]
  exact ⟨And.right,fun p => ⟨p.elim (fun q => (wheelDom q).2) (fun q => (wheelDom q).1),p⟩⟩

theorem wheelTwo (lo : 4 ≤ n) (hi : i<n+1) : 2 ≤ initialDegree n i := by
  obtain ⟨a,b,ne,ea,eb⟩ := wheelNeigh lo hi
  have zero : Card (fun _ => False) 0 := ⟨[],.nil,by simp,rfl⟩
  exact zero.missing2 (wheelCard i n) (fun _ => False.elim) ne ea eb id id

end
end T31.Search.Surface
