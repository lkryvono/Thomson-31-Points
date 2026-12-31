module
public import T31.DiskPlane

@[expose] public section

/-! A signed determinant per incidence, debited .056 per boundary edge.
Each tile then supplies .090. Each singleton edge costs at most .205. -/
namespace T31.Disk.Plane
open CaseGeometry Finset
noncomputable section

variable {Y : Config} {B : Finset Label} (P : Plane Y B)

def sgn (d : ℝ) : ℝ := if 0 < d then 1 else -1
def flow (x y z : Label) :=
  sgn (det (Y x) (Y y) (Y z)) * P.wt x * P.wt y * det (Y x) (Y y) P.p

def cost (x y z : Label) := P.flow x y z - if x ∈ B ∧ y ∈ B then 0.056 else 0

theorem at_boundary {x : Label} (h : x ∈ B) : P.wt x = 1 := by
  rw [wt,P.onB _ h,inv_one]

variable {x y z w : Label}
theorem cancel (opp : det (Y x) (Y y) (Y z)*det (Y x) (Y y) (Y w) < 0) :
    P.cost x y z + P.cost x y w ≤ 0 := by
  have n : P.flow x y z + P.flow x y w = 0 := by
    unfold flow sgn
    rcases mul_neg_iff.mp opp with ⟨a,b⟩|⟨a,b⟩
    · rw [if_pos a,if_neg (not_lt.mpr b.le)];ring
    · rw [if_neg (not_lt.mpr a.le),if_pos b];ring
  unfold cost
  split <;> linarith

theorem singleton (hx : x ∈ B) (hy : y ∈ B) (z : Label) : P.cost x y z ≤ 0.205 := by
  have h := abs_le.mp (P.small _ hx _ hy)
  rw [cost,flow,P.at_boundary hx,P.at_boundary hy,if_pos ⟨hx,hy⟩]
  unfold sgn
  split <;> linarith

theorem flow_sum (nz : det (Y x) (Y y) (Y z) ≠ 0)
    (hx : 0 < P.wt x) (hy : 0 < P.wt y) (hz : 0 < P.wt z) :
    P.flow x y z + P.flow x z y + P.flow y z x =
      |det (Y x) (Y y) (Y z)| * P.wt x * P.wt y * P.wt z := by
  have s : sgn (det (Y x) (Y z) (Y y)) = -sgn (det (Y x) (Y y) (Y z)) := by
    rw [rot (Y y) (Y x) (Y z),swap (Y x) (Y y)]
    unfold sgn
    rcases lt_or_gt_of_ne nz with h|h
    · rw [if_pos (neg_pos.mpr h),if_neg (not_lt.mpr h.le),neg_neg]
    · rw [if_neg (not_lt.mpr (neg_nonpos.mpr h.le)),if_pos h]
  have e : sgn (det (Y x) (Y y) (Y z)) * det (Y x) (Y y) (Y z) =
      |det (Y x) (Y y) (Y z)| := by
    unfold sgn
    split
    next h => rw [abs_of_pos h,one_mul]
    next h => rw [abs_of_nonpos (not_lt.mp h),neg_one_mul]
  have n := affine P.M P.mp nz
  rw [swap (Y x) (Y z) P.p] at n
  unfold flow
  rw [s,rot (Y x) (Y y) (Y z),← e]
  unfold wt at *
  have a := (inv_pos.mp hx).ne'
  have b := (inv_pos.mp hy).ne'
  have c := (inv_pos.mp hz).ne'
  field_simp
  linear_combination (sgn (det (Y x) (Y y) (Y z))) * n

theorem lower_cost (d : 0.187 < |det (Y x) (Y y) (Y z)|)
    (hx : 0.786 ≤ P.wt x) (hy : 0.786 ≤ P.wt y) (hz : 0.786 ≤ P.wt z)
    (inside : x ∉ B ∨ y ∉ B ∨ z ∉ B) :
    0.090 ≤ P.cost x y z + (P.cost x z y + P.cost y z x) := by
  have nx : 0 < P.wt x := by linarith
  have ny : 0 < P.wt y := by linarith
  have nz : 0 < P.wt z := by linarith
  have nd := abs_pos.mp (lt_trans (by norm_num : (0:ℝ) < 0.187) d)
  have f := P.flow_sum nd nx ny nz
  have b := mul_le_mul (mul_le_mul (mul_le_mul d.le hx (by norm_num) (abs_nonneg _))
    hy (by norm_num) (by positivity)) hz (by norm_num) (by positivity)
  have l := mul_le_mul d.le hx (by norm_num) (abs_nonneg _)
  have m := mul_le_mul d.le hy (by norm_num) (abs_nonneg _)
  have n := mul_le_mul d.le hz (by norm_num) (abs_nonneg _)
  unfold cost
  by_cases a : x ∈ B <;> by_cases q : y ∈ B <;> by_cases r : z ∈ B
  all_goals try exact (inside.elim (· a) (fun u => u.elim (· q) (· r))).elim
  all_goals simp only [a,q,r,and_true,true_and,and_false,false_and,ite_true,ite_false]
  all_goals first | linarith only [f,b] | (rw [P.at_boundary a,P.at_boundary q] at f;linarith only [f,n]) |
    (rw [P.at_boundary a,P.at_boundary r] at f;linarith only [f,m]) |
    (rw [P.at_boundary q,P.at_boundary r] at f;linarith only [f,l])

end
end T31.Disk.Plane

-- The local theorem audit includes private lemmas.
