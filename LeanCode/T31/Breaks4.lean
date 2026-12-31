module
public import T31.JetComplete
public import T31.LaneBranch

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
open scoped BigOperators
set_option maxRecDepth 8192
variable {d : Data} {t : Tables} {m i k j l h : ℕ} {s L H x y u v : ℝ}

def phase (L H r : ℝ) := (r-L)/(H-L)
theorem phase_mem (a : L<s) (b : s<H) : phase L H s ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos (by linarith) (by linarith),(div_lt_one (by linarith : 0 < H-L)).mpr (by linarith)⟩
theorem phase_eval (a : L<H) (s : ℝ) : mixR (phase L H s) L H = s := by
  unfold mixR phase
  field_simp [(sub_pos.mpr a).ne']
  ring
theorem phase_inv (a : L<H) (x : ℝ) : phase L H (mixR x L H) = x := by
  unfold mixR phase
  field_simp [(sub_pos.mpr a).ne']
  ring

theorem mix_lt (a : L<H) (b : x<y) : mixR x L H < mixR y L H := by
  have p := mul_pos (sub_pos.mpr b) (sub_pos.mpr a)
  unfold mixR
  linarith only [p]

def interior (d : Data) (L H : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (d.k-1-1)).filter (fun j => knot d (j+1) ∈ Ioo L H)
def ph (d : Data) (L H : ℝ) (j : ℕ) := phase L H (knot d (j+1))
def times (d : Data) (L H : ℝ) := (interior d L H).image (ph d L H)
theorem int_iff : j ∈ interior d L H ↔ j+1<d.k-1 ∧ knot d (j+1) ∈ Ioo L H := by
  simp only [interior,Finset.mem_filter,Finset.mem_range]
  exact and_congr_left' (by omega)

theorem sepE (w : knots d = true) (lh : L<H) :
    Set.InjOn (ph d L H) ↑(interior d L H) := by
  intro i hi j hj eq
  have p := (int_iff.mp hi).1
  have q := (int_iff.mp hj).1
  have E := congrArg (fun t => mixR t L H) eq
  simp only [ph,phase_eval lh] at E
  rcases lt_trichotomy i j with u|u|u
  · have g := (knots_lt (i:=i+1) w (by omega)).trans_le
      (knots_le w (by omega : i+1+1≤j+1) (by omega))
    exact (g.ne E).elim
  · exact u
  have g := (knots_lt (i:=j+1) w (by omega)).trans_le
      (knots_le w (by omega : j+1+1≤ i+1) (by omega))
  exact (g.ne E.symm).elim

def deltaF (d : Data) (m : ℕ) (u v : ℝ) (j : ℕ) :=
  max 0 (changeRate (jetForm d m j) (jetForm d m (j+1)) (knot d (j+1)) u v)
def penaltyJ (d : Data) (m : ℕ) (u v L H x : ℝ) : ℝ := by
  classical
  exact ∑ j ∈ interior d L H, if ph d L H j = x then deltaF d m u v j else 0

theorem at_break (w : knots d = true) (lh : L<H)
    (e : j ∈ interior d L H) :
    penaltyJ d m u v L H (ph d L H j) = deltaF d m u v j := by
  classical
  unfold penaltyJ
  rw [Finset.sum_eq_single_of_mem j e]
  · simp
  intro b hb h
  exact if_neg (fun eq => h (sepE w lh hb e eq))

end
end T31.One.Lane.Fix
