module
public import T31.R5.Meta
public import T31.R5.P2
public import T31.Ball.Charge

@[expose] public section

/-! Binding the integer data to the public ten-parameter reference. -/
namespace T31.Ball.Cert
open scoped RealInnerProductSpace
open T31.Orbit T31.Root CAP.Interval
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

def coordInt (i : Fin 31) (k : Fin 3) : Nat :=
  Nat.land (CAP.slot 37 xT (Nat.add (Nat.mul 3 i.val) k.val)) (CAP.mask 37)

def coords : Bool :=
  allF fun i : Fin 31 => allF fun k : Fin 3 =>
    let v := x tiny i k
    v.2.2 && Nat.blt (magnitude (2^34*v.1+2^36*scale)
      (2^34*bias+coordInt i k*scale)+2^34*v.2.1) scale

theorem coords_checked : coords = true := by decide +kernel

theorem coord_from_test {b : T31.Root.Ball} {v : ℝ} {c : ℕ} (h : Has b v) (ok : b.2.2 = true)
    (e : magnitude (2^34*b.1 + 2^36*scale) (2^34*bias + c*scale) + 2^34*b.2.1 < scale) :
    |2^34*v - ((c : ℝ) - 2^36)| ≤ 1 := by
  have ee : ((magnitude (2^34*b.1 + 2^36*scale) (2^34*bias + c*scale)) : ℝ) +
      2^34*b.2.1 < scale := by exact_mod_cast e
  rw [mag_cast] at ee
  push_cast at ee
  rw [scale_eq] at ee
  rw [abs_le]
  obtain ⟨l,u⟩ := abs_le.mp (h ok)
  have ep := (le_abs_self _).trans_lt (lt_sub_iff_add_lt.mpr ee)
  have en := (neg_le_abs _).trans_lt (lt_sub_iff_add_lt.mpr ee)
  have hp : (0:ℝ)<2^p := by positivity
  constructor <;> apply le_of_mul_le_mul_right _ hp <;> linarith

variable {d : Thomson31.Parameters}
theorem ref_close (hd : Thomson31.IsReference d) (i : Fin 31) : Close (xP i) (Thomson31.X d i) := by
  have c (k : Fin 3) : |2^34*Thomson31.X d i k -
      (((coordInt i k : ℤ) - 2^36 : ℤ) : ℝ)| ≤ 1 := by
    have e := Bool.and_eq_true_iff.mp (allF_spec (allF_spec coords_checked i) k)
    push_cast
    simpa only [show (2:ℝ)^36=68719476736 by norm_num] using coord_from_test (x_has (fit_small (reference_near hd)) i k) e.1 (Nat.blt_eq.mp e.2)
  exact ⟨c 0,c 1,c 2⟩

def rowBind (p : Row) (z : ℤ) (c : Nat) : Bool :=
  decide ((p.S:ℤ)^2*10^11 ≤ 2*(10^11-z-1)*2^60) &&
  decide (2*(10^11-z+1)*2^60 ≤ ((p.S:ℤ)+2)^2*10^11) &&
  decide (((p.hi:ℤ)^2 - 2*(10^11-z-1)*10^11)*2^34+16*10^22 ≤ c*(10:ℤ)^22)

def binds (T : Table) (D : Dat) (W : Windows) : Bool :=
  allF fun i : Fin 31 => allF fun j : Fin 31 =>
    let k := cls i j
    let r := T.row k
    (!(i < j)) || (decide (k < 94) && (r.lo == W.lo i j) && (r.hi == W.hi i j) &&
      rowBind r (gramInt i j) (CAP.slot 40 D.c k))

theorem rowBind_sound {p : Row} {z : ℤ} {c : ℕ} (h : rowBind p z c = true)
    {s x : ℝ} (hs : 0 ≤ s) (h2 : s^2 = 2-2*x) (hg : |10^11*x-(z:ℝ)| < 1) :
    (p.S:ℝ) ≤ 2^30*s ∧ 2^30*s < p.S+2 ∧ WinC c (p.hi/(10:ℝ)^11) s := by
  simp only [rowBind,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,b⟩,e⟩ := h
  have a' : (p.S:ℝ)^2*10^11 ≤ 2*(10^11-z-1)*2^60 := by exact_mod_cast a
  have b' : 2*(10^11-(z:ℝ)+1)*2^60 ≤ ((p.S:ℝ)+2)^2*10^11 := by exact_mod_cast b
  have e' : ((p.hi:ℝ)^2 - 2*(10^11-z-1)*10^11)*2^34+16*10^22 ≤ c*(10:ℝ)^22 := by exact_mod_cast e
  obtain ⟨l,u⟩ := abs_lt.mp hg
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    linarith only [a',h2,u,pow_le_pow_left₀ (by positivity) h.le 2]
  · by_contra! h
    linarith only [b',h2,l,pow_le_pow_left₀ (by positivity) h 2]
  · unfold WinC
    linarith only [e',h2,u]

theorem binds_sound {T : Table} {D : Dat} {W : Windows} (hd : Thomson31.IsReference d)
    (h : binds T D W = true) (i j : Fin 31) (ij : i < j) :
    let k := cls i j
    let r := T.row k
    let s := chord (Thomson31.X d) i j
    k < 94 ∧ r.lo = W.lo i j ∧ r.hi = W.hi i j ∧ (r.S:ℝ) ≤ 2^30*s ∧
      2^30*s < r.S+2 ∧ WinC (prD D i j).c (W.hi i j/(10:ℝ)^11) s := by
  have t := allF_spec (allF_spec h i) j
  simp only [ij, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at t
  obtain ⟨⟨⟨hk,lo⟩,hi⟩,p⟩ := t
  have e : chord (Thomson31.X d) i j ^ 2 = 2-2*⟪Thomson31.X d i, Thomson31.X d j⟫ := by
    rw [chord,norm_sub_sq_real,hd.2.1.1,hd.2.1.1]
    ring
  refine ⟨hk,lo,hi,?_⟩
  rw [← hi]
  exact rowBind_sound p (norm_nonneg _) e (gram_close hd i j ij.ne)

end
end T31.Ball.Cert
