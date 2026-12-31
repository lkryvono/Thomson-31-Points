module
public import T31.UnitG

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.One
open Finset Cert
noncomputable section

def gv (d : Data) (l : ℕ) (i : Label) := atN (Nat.shiftRight d.G (l*53816)) 1736 i
def raised (d : Data) (q u l : ℕ) :=
  if l = 0 then (u * at40 d.C q + 50000000000) / unit else 0
def lowered (u l : ℕ) := if l = 0 then u else if l = 1 then (u+1)/3 else 0
def adjusted (d : Data) (l : ℕ) (i j : Label) : ℝ :=
  let u := if i=j then 0 else d.mu
  (em d (pid i j) l : ℝ) + raised d (pid i j) u l - lowered u l
def gramV (d : Data) (l : ℕ) (i k : Label) : ℝ :=
  centered (gv d l i) k / Real.sqrt (fac * scale)

def lhsG (v u n : ℕ) := dotG (revG v false) (revG u true) + 31*pad*pad + fac*n
def rhsG (v u y : ℕ) := pad * (dotG (revG v false) unitV + dotG unitV (revG u true)) + fac*y
def gradTest (v u n y : ℕ) :=
  31 * ((lhsG v u n - rhsG v u y) + (rhsG v u y - lhsG v u n)) ≤ fac

theorem grad_err {v u n y : ℕ} (h : gradTest v u n y) :
    |((y:ℝ)-n)*fac - ∑ k, centered v k * centered u k| ≤ fac/31 := by
  rw [← center_eq]
  have eq : ((y:ℝ)-n)*fac - ((dotG (revG v false) (revG u true):ℝ) + 31*pad*pad -
      pad*(dotG (revG v false) unitV + (dotG unitV (revG u true):ℝ))) =
      (rhsG v u y:ℝ) - lhsG v u n := by unfold rhsG lhsG; push_cast; ring
  rw [eq]
  unfold gradTest at h
  have e : |(rhsG v u y:ℝ) - lhsG v u n| =
      (((lhsG v u n - rhsG v u y) + (rhsG v u y - lhsG v u n) : ℕ):ℝ) := by
    rcases le_total (lhsG v u n) (rhsG v u y) with l|l
    · rw [Nat.sub_eq_zero_of_le l,zero_add,Nat.cast_sub l,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr l))]
    rw [Nat.sub_eq_zero_of_le l,add_zero,Nat.cast_sub l,abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr l))]
    ring
  rw [e]
  have hr := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_mul,Nat.cast_ofNat] at hr
  linarith only [hr]

theorem bind_eq (n : ℕ) (f : ℕ → Bool) : bindN n f = f n := rfl
theorem branch (b : Bool) (x y : ℕ) : (bif b then x else y) = if b = true then x else y := by cases b <;> rfl
def slotG (d : Data) (q l i j v u : ℕ) :=
  let w := bif Nat.beq i j then 0 else d.mu
  let n := bif Nat.beq l 0 then w else bif Nat.beq l 1 then Nat.div (Nat.add w 1) 3 else 0
  let t := bif Nat.beq l 0 then Nat.div (Nat.add (Nat.mul w (at40 d.C q)) 50000000000) unit else 0
  gradTest v u n (em d q l + t)

theorem slot_ok (d : Data) (q l : ℕ) (i j : Label) (v u : ℕ)
    (s : slotG d q l i j v u) :
    let w := if i=j then 0 else d.mu
    gradTest v u (lowered w l) (em d q l + raised d q w l) := by
  simp only [slotG,branch,Nat.beq_eq,Fin.val_inj] at s
  exact s

theorem unbind {v : ℕ} {f : ℕ → Bool} (h : bindN v f = true) : f v = true := h
theorem matrix_raw {d : Data} {l : ℕ} (ok : sqmatrix d l = true) (i j : Label) (ij : i ≤ j) :
    let u := if i=j then 0 else d.mu
    gradTest (gv d l i) (gv d l j) (lowered u l)
      (em d (pid i j) l + raised d (pid i j) u l) := by
  unfold sqmatrix at ok
  have a := unbind ok
  have b := forall_ok a j j.isLt
  have c := unbind b
  have r := forall_ok c i (show i.val < j.val+1 from Nat.lt_succ_of_le ij)
  apply slot_ok
  have r1 := unbind r
  have r2 := unbind r1
  have r3 := unbind r2
  have r4 := unbind r3
  have r5 := unbind r4
  have r6 := unbind r5
  have r7 := unbind r6
  have s := Nat.le_of_ble_eq_true r7
  exact s

theorem adjusted_sym (d : Data) (l : ℕ) (i j : Label) : adjusted d l i j = adjusted d l j i := by
  simp only [adjusted,pid_swap i.val j.val,eq_comm (a:=i)]

theorem matrix_close {d : Data} {l : ℕ} (ok : sqmatrix d l = true) (i j : Label) :
    |adjusted d l i j / scale - ∑ k, gramV d l i k * gramV d l j k| ≤ (1/scale)/31 := by
  wlog hij : i ≤ j generalizing i j
  · rw [adjusted_sym d l i j]
    simp_rw [mul_comm (gramV d l i _) (gramV d l j _)]
    exact this j i (le_of_not_ge hij)
  have s := grad_err (matrix_raw ok i j hij)
  rw [Nat.cast_add] at s
  change |adjusted d l i j * fac - ∑ k, centered (gv d l i) k * centered (gv d l j) k| ≤ _ at s
  have pos : 0 < (fac:ℝ) * scale := by unfold fac scale; positivity
  have id (k : Label) : gramV d l i k * gramV d l j k =
      centered (gv d l i) k * centered (gv d l j) k / ((fac:ℝ) * scale) := by
    unfold gramV
    rw [div_mul_div_comm,Real.mul_self_sqrt pos.le]
  simp_rw [id]
  rw [← sum_div,show adjusted d l i j / scale = adjusted d l i j * fac / ((fac:ℝ)*scale) by
        unfold fac scale; norm_num; ring,
    ← sub_div,abs_div,abs_of_pos pos]
  refine le_trans (div_le_div_of_nonneg_right s pos.le) (le_of_eq ?_)
  unfold fac scale
  norm_num
end
end T31.One
