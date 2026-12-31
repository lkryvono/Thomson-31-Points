module
public import T31.Coupled
public import T31.RouteSound4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Cert CaseGeometry
noncomputable section

theorem subdir {j : ℕ} (hj : j<3) (d : Data) (i : ℕ) :
    atN (atN d.F 24 i) 8 j = dir d i j := by
  change _ = atN d.F 8 (3*i+j)
  rw [fetch,fetch,fetch,pow_add,pow_mul,show (2^8:ℕ)^3=2^24 by norm_num,← Nat.div_div_eq_div_mul]
  generalize d.F / (2^24)^i = a
  interval_cases j <;> norm_num <;> omega

theorem cyclic_dir {d : Data} (ht : topology d = true) {i : ℕ} (hi : i<58) :
    cyclic d (dir d i 0) (dir d i 1) = true ∧ cyclic d (dir d i 1) (dir d i 2) = true ∧
    cyclic d (dir d i 2) (dir d i 0) = true := by
  have b := forall_ok (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).2 i hi
  have c := b
  simp only [bind_eq] at c
  rw [subdir (by decide : 0<3),subdir (by decide : 1<3),subdir (by decide : 2<3)] at c
  simpa only [Bool.and_eq_true,and_assoc] using c

theorem cyc_info {d : Data} {x y : ℕ} (h : cyclic d x y = true) :
    x < 174 ∧ orient d x 1 = orient d y 0 ∧ orient d x 2 = orient d y 1 := by
  simp only [cyclic,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  exact ⟨Nat.lt_succ_of_le h.1.1,h.1.2,h.2⟩

theorem dir_lt {d : Data} (ht : topology d = true) {i : ℕ} (hi : i<58) {j : ℕ} (hj : j<3) :
    dir d i j < 174 := by
  obtain ⟨x,y,z⟩ := cyclic_dir ht hi
  interval_cases j
  · exact (cyc_info x).1
  · exact (cyc_info y).1
  exact (cyc_info z).1

def sideR (Y : Config) (d : Data) (dr : ℕ) := chord Y (ends d (dr/2)).1 (ends d (dr/2)).2
def meshVal (t : Tables) (k : ℕ) := (at40 (t.mesh k) 0:ℝ) / scale

theorem side_box {d : Data} (ht : topology d = true) {Y : Config} (bx : Box Y d)
    {dr : ℕ} (h : dr<174) :
    (lo d (dr/2):ℝ)/scale ≤ sideR Y d dr ∧ sideR Y d dr ≤ (hi d (dr/2):ℝ)/scale := by
  have n : dr/2 < 87 := by omega
  obtain ⟨ne,r,_⟩ := ends_info ht n
  have e : isEdge (dr/2+2) = true := by
    simp only [isEdge,Bool.and_eq_true,Nat.ble_eq];omega
  have t := bx _ _ ne.ne _ r e
  rw [Nat.add_sub_cancel] at t
  exact t

theorem slice_range {d : Data} {Y : Config} (ht : topology d = true) (bx : Box Y d)
    {t : Tables} {rows : ℕ → ℕ} {a : Cert.Face} {i j : ℕ} (h : i<58) (v : j<3)
    (test : B4.slices d t rows i a j = true) :
    InRange (meshVal t) (sideR Y d (dir d i j)) (atN a.tp.roots 24 j) := by
  have u := test
  simp only [B4.slices,bind_eq] at u
  simp only [Bool.and_eq_true,Nat.ble_eq] at u
  obtain ⟨l,r⟩ := side_box ht bx (dir_lt ht h v)
  exact ⟨le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr u.1.1.1.2) scale_pos.le) l,
    le_trans r (div_le_div_of_nonneg_right (Nat.cast_le.mpr u.1.1.2) scale_pos.le),fetch_lt ..,u.1.1.1.1.1⟩
end
end T31.One
