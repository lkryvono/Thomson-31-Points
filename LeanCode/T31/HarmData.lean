module
public import T31.Matrix4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace T31.One
open Finset Cert
noncomputable section

def Checked (d : Data) := every (sqmatrix d) 7 = true
theorem started {q : B4.Pack} (ok : B4.check q = true) : common q.r.d = true := by
  unfold B4.check B4.start headOK at ok
  simp only [Bool.and_eq_true] at ok
  exact ok.1.1.1.1.1.1.1.1
theorem matrix_ok {q : B4.Pack} (ok : B4.check q = true) : Checked q.r.d :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (started ok)).1).2
theorem total_ok {q : B4.Pack} (ok : B4.check q = true) : total q.r.d = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (started ok)).1).1).2

def extended (d : Data) (l : ℕ) (i j : Label) : ℝ :=
  if l < 7 then adjusted d l i j / scale else (at40 d.tail (l-7):ℝ) / scale
def chargeM (d : Data) (l : ℕ) (i j : Label) : ℕ :=
  if l < 7 then em d (pid i j) l else at40 d.tail (l-7)
def errM (l : ℕ) : ℝ := if l < 7 then 1/scale else 0
def gramMat (d : Data) (l : ℕ) (i k : Label) : ℝ :=
  if l < 7 then gramV d l i k else if k=0 then Real.sqrt ((at40 d.tail (l-7):ℝ)/scale) else 0

def harmonicData (d : Data) (h : Checked d) : Harmonic where
  M l := extended d l
  G l := gramMat d l
  err l := errM l
  sym := by
    intro l i j
    simp only [extended,adjusted_sym d l i j]
  close := by
    intro l i j
    by_cases b : l.val < 7
    · simp only [extended,gramMat,errM,b,if_true]
      exact matrix_close (forall_ok h _ b) i j
    simp only [extended,gramMat,errM,b,if_false]
    rw [sum_eq_single (0:Label)]
    · simp only [if_true,Real.mul_self_sqrt (show 0 ≤ (at40 d.tail (l.val-7):ℝ) / scale by unfold scale; positivity)]
      simp
    · intro k _ ne
      simp [ne]
    simp

theorem extended_diag (d : Data) (l : ℕ) (i : Label) :
    extended d l i i = (chargeM d l i i:ℝ) / scale := by
  by_cases b : l < 7
  · have eq : adjusted d l i i = (em d (pid i i) l : ℝ) := by
      simp [adjusted,raised,lowered,unit]
    simp [extended,chargeM,eq,b]
  simp [extended,chargeM,b]

theorem trace_eq (d : Data) (h : Checked d) :
    (harmonicData d h).trace = ((diag d:ℝ)+217)/scale := by
  change ∑ l : Fin 24, ((∑ i, extended d l i i) + 31 * errM l) = _
  simp_rw [extended_diag]
  rw [sum_add_distrib,sum_comm,← mul_sum]
  have e : ∑ l : Fin 24, errM l = 7 / scale := by
    rw [Fin.sum_univ_eq_sum_range,show 24=7+17 by decide,sum_range_add]
    have a (k : ℕ) (hk : k ∈ range 7) : errM k = 1 / scale := by simp [errM,mem_range.mp hk]
    have b (k : ℕ) : errM (7+k) = 0 := by simp [errM]
    rw [sum_congr rfl a]
    simp [b]; ring
  have g (i : Label) : ∑ l : Fin 24, (chargeM d l i i:ℝ)/scale =
      ((sigma (fun l => em d (pid i i) l) 7:ℝ) + sigma (at40 d.tail) 17)/scale := by
    rw [← sum_div,← Nat.cast_sum]
    rw [← Nat.cast_add]
    apply congrArg (fun z : ℕ => (z:ℝ)/scale)
    rw [← sigma_fin (fun l => chargeM d l i i) 24,sigma_range,show 24=7+17 by decide,sum_range_add,sigma_range,sigma_range]
    refine congrArg₂ (·+·) (sum_congr rfl fun k hk => ?_) (sum_congr rfl fun k _ => ?_)
    · simp [chargeM,mem_range.mp hk]
    simp [chargeM]
  rw [e]
  simp_rw [g]
  simp only [Cert.diag,show ∀ x y, Nat.add x y = x+y from fun _ _ => rfl,
    show ∀ x y, Nat.mul x y = x*y from fun _ _ => rfl,← sum_div,sum_add_distrib,
    sum_const,card_univ,Label,Fintype.card_fin,nsmul_eq_mul,sigma_fin]
  push_cast
  ring
end
end T31.One
