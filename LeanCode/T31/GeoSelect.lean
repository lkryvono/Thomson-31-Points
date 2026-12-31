module
meta import T31Reader
public import T31.GeoRoot

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed CaseGeometry
open scoped Classical
noncomputable section

-- GenWRoot.pick for variable centre degree and 31 labels.
def origins (A : Hull27.Atlas) (n : ℕ) := univ.filter (fun v => (A.nbr v).card=n)
def nearby (A : Hull27.Atlas) (n : ℕ) (v : Hull27.Label) :=
  (origins A n).filter (fun w => A.edge v w)
def weighted (A : Hull27.Atlas) (n : ℕ) (s : Hull27.Label → ℕ) (w v : Hull27.Label) : ℕ :=
  let b := count A n
  let k := (nearby A n v).card
  if v=w then b*s v else if (A.nbr v).card=n then 0 else
    if A.edge v w then b*s v/k else if k=0 then s v else 0

def Favorable (A : Hull27.Atlas) (n : ℕ) (s : Hull27.Label → ℕ) (w : Hull27.Label) :=
  (A.nbr w).card=n ∧ ∑ v, weighted A n s w v ≤ ∑ v,s v

theorem pickSeed (A : Hull27.Atlas) (n : ℕ) (s : Hull27.Label → ℕ)
    (pos : 0 < count A n) : ∃ w, Favorable A n s w := by
  let b := count A n
  let S := origins A n
  have card : S.card=b := rfl
  have col (v) : ∑ w ∈ S, weighted A n s w v ≤ b*s v := by
    by_cases h : (A.nbr v).card=n
    · have eq : ∀ w ∈ S, weighted A n s w v = if v=w then b*s v else 0 := by
        intro w _
        simp [weighted,h,b]
      have hv : v∈S := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [sum_congr rfl eq,sum_ite_eq,if_pos hv]
    have ne (w) (m : w∈S) : v≠w := fun e => h (e.symm ▸ (mem_filter.mp m).2)
    by_cases z : (nearby A n v).card=0
    · have eq : ∀ w ∈ S, weighted A n s w v = s v := by
        intro w hw
        have no : ¬A.edge v w := fun e => notMem_empty w
          (card_eq_zero.mp z ▸ (show w∈nearby A n v from mem_filter.mpr ⟨hw,e⟩))
        simp [weighted,ne w hw,h,no,z]
      rw [sum_congr rfl eq,sum_const,card,smul_eq_mul]
    · have eq : ∀ w ∈ S, weighted A n s w v =
          if A.edge v w then b*s v/(nearby A n v).card else 0 := by
        intro w hw
        simp [weighted,ne w hw,h,z,b]
      rw [sum_congr rfl eq,←sum_filter,sum_const,smul_eq_mul]
      exact Nat.mul_div_le _ _
  have bound : ∑ w ∈ S, ∑ v,weighted A n s w v ≤ ∑ _w ∈ S,∑ v,s v := by
    rw [sum_comm,sum_const,card,smul_eq_mul,mul_sum]
    exact sum_le_sum (fun v _ => col v)
  obtain ⟨w,hw,le⟩ := exists_le_of_sum_le (card_pos.mp pos) bound
  exact ⟨w,(mem_filter.mp hw).2,le⟩

theorem centerPos {Y : Config} {B : Faceted Y} (g : Ready31 B) :
    0 < count B.atlas (center (classOf B.atlas)) := by
  obtain ⟨i,h⟩ := centerExists g
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [B.nbr_eq]; exact h⟩⟩

end
end T31.Search.Surface
