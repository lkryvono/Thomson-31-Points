module
public import T31.Frame
public import T31.B4
public import T31.R5.Packed

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace T31.One
open Cert CaseGeometry
noncomputable section

theorem forall_ok {f : ℕ → Bool} {n : ℕ} (h : every f n = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|a
    · exact h.1
    exact ih h.2 a

theorem pid_swap (i j : ℕ) : pid i j = pid j i := by
  unfold pid
  rcases lt_trichotomy i j with l|l|l
  · rw [show i.ble j = true from Nat.ble_eq_true_of_le l.le,show j.ble i = false from Bool.eq_false_iff.mpr (fun z => (not_le.mpr l) (Nat.le_of_ble_eq_true z))]
    rfl
  · rw [l]
  rw [show j.ble i = true from Nat.ble_eq_true_of_le l.le,show i.ble j = false from Bool.eq_false_iff.mpr (fun z => (not_le.mpr l) (Nat.le_of_ble_eq_true z))]
  rfl

theorem start_top {q : B4.Pack} (ok : B4.check q = true) : topology q.r.d = true := by
  have h := (Bool.and_eq_true_iff.mp ok).1
  unfold B4.start headOK common at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.1.2

theorem hasGuard {d : Data} (h : topology d = true) (i j : Label) (hj : i ≠ j) :
    Cert.guard d (pid i j) (role d (pid i j)) = true := by
  have lt (i j : Label) (hij : i < j) : Cert.guard d (pid i j) (role d (pid i j)) = true := by
    unfold topology at h
    simp only [Bool.and_eq_true] at h
    have q := forall_ok (forall_ok h.1.1.2 j j.isLt) i hij
    change (Cert.guard d (pid i j) (role d (pid i j)) && _ && _ && _) = true at q
    exact (((Bool.and_eq_true_iff.mp q).1 |> Bool.and_eq_true_iff.mp).1 |> Bool.and_eq_true_iff.mp).1
  rcases lt_or_gt_of_ne hj with l|l
  · exact lt i j l
  rw [pid_swap]
  exact lt j i l

def Matches {Y : Config} (A : Faceted Y) (d : Data) :=
  ∀ i j : Label, i ≠ j → (isEdge (role d (pid i j)) = true ↔ A.Edge i j)
def Box (Y : Config) (d : Data) :=
  ∀ i j : Label, i ≠ j → ∀ e, role d (pid i j) = e → isEdge e = true →
    (lo d (e - 2) : ℝ) / 10^11 ≤ chord Y i j ∧ chord Y i j ≤ (hi d (e - 2) : ℝ) / 10^11

theorem guard_sound {Y : Config} {A : Faceted Y} (hg : Ready31 A) {d : Data}
    (ht : topology d = true) (code : Matches A d) (hb : Box Y d) :
    Ball.Contains (Ball.Cert.Packed.windows d.W) Y := by
  intro i j ij
  let k := pid i j
  let e := role d k
  have eq : role d (pid i j) = e := rfl
  change (at40 d.W (2*k) : ℝ) / 10^11 ≤ chord Y i j ∧ chord Y i j ≤ (at40 d.W (2*k+1) : ℝ) / 10^11
  have g : Cert.guard d k e = true := hasGuard ht i j ij
  unfold Cert.guard at g
  simp only [Bool.and_eq_true,Nat.ble_eq] at g
  have cmp {x y : ℕ} (h : x ≤ y) : (x : ℝ) / 10^11 ≤ (y : ℝ) / 10^11 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  cases q : isEdge e with
  | true =>
    rw [q] at g
    have a := hb i j ij e eq q
    exact ⟨(cmp g.1).trans a.1,a.2.trans (cmp g.2)⟩
  | false =>
    rw [q] at g
    have hn : ¬ A.Edge i j := fun z => Bool.noConfusion (q.symm.trans ((code i j ij).mpr z))
    have low : (85300000000:ℝ) / 10^11 ≤ chord Y i j := by
      have hh := lt_of_not_ge (fun h => hn (hg.geo.contact i j ij h))
      linarith
    have up : chord Y i j ≤ (200000000000:ℝ) / 10^11 := by
      unfold chord
      apply (norm_sub_le _ _).trans
      rw [hg.geo.admiss.2,hg.geo.admiss.2]
      norm_num
    exact ⟨(cmp g.1).trans low,up.trans (cmp g.2)⟩
end
end T31.One
