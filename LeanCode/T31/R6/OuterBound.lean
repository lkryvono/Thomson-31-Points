module
public import T31.R6.KGate

@[expose] public section
namespace T31.Rims.Outer
open Face Two Finset
noncomputable section
set_option maxHeartbeats 1400000
def fast (p : Poly) (a b : ℤ) (l : List ℤ) :=
  (last first l == 2*den) && Kron.test (diff p a b) 3328 den first l
def safe (t : Table) :=
  fast t.raw 0 0 t.cuts.zero && fast t.raw (98*t.inputs.k) (100*t.inputs.k) t.cuts.short &&
  fast t.raw (100*t.inputs.a) (100*t.inputs.b) t.cuts.first &&
  fast t.raw (100*t.inputs.c) (100*t.inputs.d) t.cuts.second

namespace Table
variable (t : Table)

theorem series_eq (len : t.h.length = 35) (z : ℝ) :
    t.p.H z = ser t.h z / P16.S := by
  unfold p Price.H data Coeff.price series ser
  dsimp only
  rw [len,sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem phi (cert : verify t.h t.raw = true) (r : ℝ) :
    ev t.raw r = K*P16.S*t.p.H (1-r^2/2) := by
  have len := cert
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at len
  rw [identity cert,series_eq _ len.1.1]
  field_simp [P16.pos.ne']

def total : ℕ → ℤ
  | 0 => 0
  | n+1 => total n + t.h.getD n 0

theorem ser_one (len : t.h.length = 35) : ser t.h 1 = t.total 35 := by
  simp only [ser,len,Zonal.P_one,mul_one]
  suffices ∀ n : ℕ, (∑ l ∈ range n, (t.h.getD l 0:ℝ)) = t.total n from this _
  intro n
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,sum_range_succ,ih,Int.cast_add]

def baseline (v : ℤ) := decide (2*v ≤ 31^2 * t.h.getD 0 0 - 31*t.total 35)
theorem base {b : ℤ} (len : t.h.length = 35) (h : t.baseline b = true) :
    (b:ℝ) ≤ P16.S*t.p.base := by
  have e : (2:ℝ)*b ≤ 31^2 * (t.h.getD 0 0:ℝ) - 31*t.total 35 := by
    exact_mod_cast of_decide_eq_true h
  rw [Price.base,t.series_eq len,t.ser_one len]
  change (b:ℝ) ≤ P16.S*((31^2*((t.h.getD 0 0:ℝ)/P16.S) - 31*(t.total 35/P16.S))/2)
  norm_num [P16.S] at e ⊢
  linarith

theorem paid (cert : verify t.h t.raw = true) {a b : ℤ} {l : List ℤ}
    (pass : fast t.raw a b l = true) {r : ℝ} (lo : C ≤ r) (hi : r ≤ 2) :
    ((a:ℝ) - b*r^2)/(100*P16.S) ≤ t.p.rem r := by
  simp only [fast,Bool.and_eq_true,beq_iff_eq] at pass
  unfold C at lo
  have h := Kron.test_ok (d:=den) (by decide) pass.2 (x:=r)
    (by norm_num [first,den];linarith) (by rw [pass.1];norm_num [den];linarith)
  simp only [diff,ev_cons,ev_add,ev_smul,ev_nil,t.phi cert] at h
  norm_num [K,P16.S] at h
  have rp : 0 < r := by linarith
  rw [Price.rem,le_sub_iff_add_le,← one_div,le_div_iff₀ rp]
  norm_num [P16.S]
  linarith

def correct :=
  t.h.all (fun c => decide (0 ≤ c)) &&
  decide (0 ≤ t.inputs.k ∧ 0 ≤ t.inputs.b ∧ 0 ≤ t.inputs.d ∧
    5*t.inputs.a ≤ 7*t.inputs.b ∧ 5*t.inputs.c ≤ 7*t.inputs.d ∧
    0 ≤ t.inputs.u ∧ 0 ≤ t.inputs.v ∧ 0 ≤ t.inputs.w)
theorem valid (cert : verify t.h t.raw = true) (nat : t.correct = true)
    (pay : safe t = true) : t.p.Valid := by
  have len := cert
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at len
  simp only [correct,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at nat
  obtain ⟨hl,k,b,d,a,c,u,v,w⟩ := nat
  apply Coeff.valid
  · norm_num [data,C]
  · intro l _ hi
    have low : l < t.h.length := by change l ≤ 34 at hi;rw [len.1.1];omega
    have z := hl (t.h[l]) (List.getElem_mem low)
    apply div_nonneg _ P16.pos.le
    rw [List.getD_eq_getElem _ _ low]
    exact_mod_cast z
  · exact div_nonneg (by exact_mod_cast k) P16.pos.le
  · exact div_nonneg (by exact_mod_cast b) P16.pos.le
  · exact div_nonneg (by exact_mod_cast d) P16.pos.le
  · simp only [data,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast a) P16.pos.le
  · simp only [data,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast c) P16.pos.le
  · exact div_nonneg (by exact_mod_cast u) P16.pos.le
  · exact div_nonneg (by exact_mod_cast v) P16.pos.le
  · exact div_nonneg (by exact_mod_cast w) P16.pos.le
  intro r hr hr'
  simp only [safe,Bool.and_eq_true] at pay
  obtain ⟨⟨⟨zero,short⟩,one⟩,two⟩ := pay
  refine ⟨le_trans ?_ (t.paid cert zero hr hr'),le_trans ?_ (t.paid cert short hr hr'),
    le_trans ?_ (t.paid cert one hr hr'),le_trans ?_ (t.paid cert two hr hr')⟩
  all_goals norm_num [data,Coeff.price,P16.S] <;> apply le_of_eq <;> ring
def coefficients (L : ℝ) : Coeff := { t.data with L := L }
theorem validL {L : ℝ} (h : 1.0623-C ≤ L) (cert : verify t.h t.raw = true)
    (nat : t.correct = true) (pay : safe t = true) : (t.coefficients L).price.Valid := by
  have hp := t.valid cert nat pay
  simp only [correct,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at nat
  obtain ⟨_,_,_,_,_,_,u,v,w⟩ := nat
  apply Coeff.valid (t.coefficients L) h hp.harmonic hp.kap hp.b0 hp.d0 hp.ab hp.cd
  · exact div_nonneg (by exact_mod_cast u) P16.pos.le
  · exact div_nonneg (by exact_mod_cast v) P16.pos.le
  · exact div_nonneg (by exact_mod_cast w) P16.pos.le
  exact hp.residual
end Table
end
end T31.Rims.Outer
