module
public import T31.Ledger15

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
namespace Ledger15
open T31 T31.Census T31.CaseGeometry T31.Assembly T31.Rims T31.Redis Finset
noncomputable section
def multiplicity (k q : ℕ) :=
  let a := k%32
  let b := k/32%32
  let c := k/1024
  match q with
    | 0 => a
    | 1 => 12+b+2*c-2*a
    | 2 => 19+a-(2*b+3*c)
    | 3 => b
    | 4 => c
    | _ => 0

variable {Y : Config} {A : Faceted Y}
variable (g : Ready31 A) (hi : ∀ i, deg A i ≤ 8) (lo : (eight A).card ≤ 1)
include g hi lo
theorem counts_eq (q : ℕ) (hq : q<5) : multiplicity (index A) q = n A q := by
  obtain ⟨_,u,v⟩ := complete g hi lo
  obtain ⟨a,b⟩ := counts g hi
  rw [← eight_count] at lo
  have B : n A 3<32 := by omega
  have C : n A 0<32 := by omega
  have e0 : index A % 32 = n A 0 := by unfold index code; omega
  have e3 : index A / 32 % 32 = n A 3 := by unfold index code; omega
  have e4 : index A / 1024 = n A 4 := by unfold index code; omega
  interval_cases q <;> simp only [multiplicity,e0,e3,e4] <;> omega

theorem billed (p : ℕ → ℤ) :
    bill (index A) p = ∑ i, p (color A i) := by
  have c := counts_eq g hi lo
  have m : bill (index A) p = ∑ j ∈ range 5, (multiplicity (index A) j:ℤ) * p j := by
    simp only [bill,price,sum_range_succ,sum_range_zero,zero_add,multiplicity]
  rw [m]
  refine Eq.trans (sum_congr rfl fun j hj => congrArg (fun z : ℕ => (z:ℤ)*p j)
    (c j (mem_range.mp hj))) ?_
  simp only [n,mult,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  have h : color A i < 5 := by unfold color; have := hi i; omega
  rw [sum_eq_single_of_mem (color A i) (mem_range.mpr h)]
  · simp [one]
  · intro j _ hj
    simp [one,hj]

def fit (tbl : ℕ → Bill) (d : Data) (k : ℕ) :=
  (List.range 5).all fun j => decide (multiplicity k j ≤ d.cap j ∧
    (0 < multiplicity k j → j < d.K) ∧ (0 < multiplicity k j → d.low j=(tbl k).g j))

theorem palette_color : Coloring A (color A) 1 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold color
    have := hi i
    omega
  · intro i j ij
    have a : 4 ≤ deg A i := g.four i
    have b : 4 ≤ deg A j := g.four j
    have c : deg A i = 4 → deg A j ≠ 4 := g.independent i j ij
    unfold color
    omega
  · rw [← eight_count] at lo
    have e (i : ℕ) : mark i = one 4 i := by simp [one,mark,eq_comm]
    unfold count
    simp_rw [e]
    exact lo

theorem at_i (i : T31.Label) : 0 < multiplicity (index A) (color A i) := by
  rw [counts_eq g hi lo _ ((palette_color g hi lo).range i)]
  unfold n mult
  have v := single_le_sum (f:=fun j => one (color A i) (color A j))
    (s:=univ) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [show one (color A i) (color A i) = 1 by simp [one]] at v
  exact v

theorem palette {tbl : ℕ → Bill} {d : Data} (h : fit tbl d (index A)=true) :
    d.Palette A (color A) 1 ∧ d.limit (color A) (tbl (index A)).B =
      (tbl (index A)).B - bill (index A) (tbl (index A)).g := by
  simp only [fit,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  have r := (palette_color g hi lo).range
  have f := at_i g hi lo
  refine ⟨⟨palette_color g hi lo,fun i => (h _ (r i)).2.1 (f i),?_⟩,?_⟩
  · intro j
    by_cases q : j<5
    · have a := (h j q).1
      rwa [counts_eq g hi lo _ q] at a
    · have z (i) : j ≠ color A i := by have := r i; omega
      simp [mult,one,z]
  · rw [Data.limit,billed g hi lo]
    exact congrArg ((tbl (index A)).B - ·) (sum_congr rfl fun i _ => (h _ (r i)).2.2 (f i))
end
end Ledger15

-- The local theorem audit includes private lemmas.
