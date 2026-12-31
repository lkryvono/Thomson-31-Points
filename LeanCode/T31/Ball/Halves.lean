module
public import T31.Ball.Bits
public import T31.Ball.Curve

@[expose] public section

namespace T31.Ball.Bern
open CAP
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def Line (n s h o : ℕ) : Prop :=
  ∀ i, i ≤ n → o+s*i < 60 ∧ ∀ k, k ≤ n →
    slot w (h <<< (w*s*k)) (o+s*i) = if i=k then mask w else 0

def testLines (n s h b m : ℕ) : Bool :=
  (List.range m).all fun j => (List.range (n+1)).all fun i =>
    (b*j+s*i < 60) && (List.range (n+1)).all fun k =>
      slot w (h <<< (w*s*k)) (b*j+s*i) == (if i=k then mask w else 0)

theorem test_sound (n s h b m : ℕ) (ok : testLines n s h b m = true) :
    ∀ j, j < m → Line n s h (b*j) := by
  simp only [testLines,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at ok
  intro j hj i hi
  exact ⟨by have := (ok j hj i hi).1; omega, (ok j hj i hi).2⟩

theorem rows (j : ℕ) (hj : j ≤ 4) : Line 11 1 headX (12*j) :=
  test_sound 11 1 headX 12 5 (by decide +kernel) j (by omega)
theorem cols (i : ℕ) (hi : i ≤ 11) : Line 4 12 headY i := by
  simpa only [one_mul] using test_sound 4 12 headY 1 12 (by decide +kernel) i (by omega)

noncomputable section
def entry (e z i : ℕ) : ℝ := slot w z i / (2:ℝ)^e - 1
theorem scale_entry {e z n j : ℕ} (h : Small e z) (he : e+n < w) (hj : j < 60) :
    entry (e+n) (z <<< n) j = entry e z j := by
  unfold entry
  rw [scale_ok h he hj,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  field_simp

theorem avg_entry {e z s j : ℕ} (h : Small e z) (he : e+1 < w) (hj : j < 60) :
    entry (e+1) (step s z) j = mix (1/2) (entry e z j) (entry e z (s+j)) := by
  unfold entry mix
  rw [(step_ok (s:=s) h he).2 _ hj,Nat.cast_add,pow_succ]
  ring

theorem choose_entry {e h z y j : ℕ} (hj : j < 60) {p : Prop} [Decidable p]
    (hp : slot w h j = if p then mask w else 0) :
    entry e (pick h z y) j = if p then entry e z j else entry e y j := by
  unfold entry
  rw [pick_slot h z y j hj hp]
  split <;> rfl

theorem halves_entries {n s h o e z : ℕ} (hl : Line n s h o) (he : e+n < w) (hz : Small e z)
    (f : ℕ → ℝ) (hf : ∀ i, i ≤ n → entry e z (o+s*i) = f i) (i : ℕ) (hi : i ≤ n) :
    entry (e+n) (halves s h n z).1 (o+s*i) = curve i (1/2) f ∧
    entry (e+n) (halves s h n z).2 (o+s*i) = curve (n-i) (1/2) (fun j => f (i+j)) := by
  induction n generalizing e z f i with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact ⟨hf 0 le_rfl,hf 0 le_rfl⟩
  | succ n ih =>
    have hln : Line n s h o := fun j hj => ⟨(hl j (by omega)).1,
      fun k hk => (hl j (by omega)).2 k (by omega)⟩
    let g := fun k => mix (1/2) (f k) (f (k+1))
    have hg : ∀ k, k ≤ n → entry (e+1) (step s z) (o+s*k) = g k := by
      intro k hk
      rw [avg_entry hz (by omega) (hl k (by omega)).1,
        show s+(o+s*k) = o+s*(k+1) by ring,hf _ (by omega),hf _ (by omega)]
    have ih' := ih hln (e:=e+1) (by omega) (step_ok (s:=s) hz (by omega)).1 g hg
    rw [show e+1+n = e+(n+1) by omega] at ih'
    have hj := (hl i hi).1
    have h0 := (hl i hi).2 0 (by omega)
    simp only [Nat.mul_zero,Nat.shiftLeft_zero] at h0
    rw [halves]
    change entry _ (pick h (z <<< (n+1)) ((halves s h n (step s z)).1 <<< (w*s))) _ = _ ∧
      entry _ (pick (h <<< (w*s*(n+1))) (z <<< (n+1)) (halves s h n (step s z)).2) _ = _
    rw [choose_entry hj h0,choose_entry hj ((hl i hi).2 (n+1) le_rfl),scale_entry hz he hj,hf _ hi]
    constructor
    · cases i with
      | zero => rw [if_pos rfl]; rfl
      | succ i =>
        rw [if_neg (by omega),show o+s*(i+1) = s+(o+s*i) by ring,curve_step]
        unfold entry
        rw [push_slot]
        exact (ih' i (by omega)).1
    · split
      · next h' => rw [h', Nat.sub_self,curve,Nat.add_zero]
      · next h' =>
        rw [show n+1-i=n-i+1 by omega,curve_step,(ih' i (by omega)).2]
        rfl

end
end T31.Ball.Bern

noncomputable section
namespace T31.Ball.Bern
set_option Elab.async false
theorem line_eval {n s h o e z : ℕ} (hl : Line n s h o) (he : e+n < w) (hz : Small e z)
    (t : ℝ) :
    curve n t (fun i => entry (e+n) (halves s h n z).1 (o+s*i)) =
      curve n (t/2) (fun i => entry e z (o+s*i)) ∧
    curve n t (fun i => entry (e+n) (halves s h n z).2 (o+s*i)) =
      curve n ((1+t)/2) (fun i => entry e z (o+s*i)) := by
  have a := halves_entries hl he hz (fun i => entry e z (o+s*i)) (fun _ _ => rfl)
  rw [← curve_left,← curve_right]
  exact ⟨congr_curve _ (fun i hi => (a i hi).1),congr_curve _ (fun i hi => (a i hi).2)⟩

def grid (x : Bool) (e z : ℕ) (u v : ℝ) :=
  curve (degree (!x)) v fun j => curve (degree x) u fun i =>
    entry e z (stride (!x)*j+stride x*i)

theorem swap_grid (x : Bool) (e z : ℕ) (u v : ℝ) : grid x e z u v = grid (!x) e z v u := by
  unfold grid
  rw [Bool.not_not,curve_swap]
  simp only [add_comm]

theorem grid_split {x : Bool} {e z : ℕ} (he : e+degree x < w) (hz : Small e z) (u v : ℝ) :
    grid x (e+degree x) (halves (stride x) (first x) (degree x) z).1 u v =
        grid x e z (u/2) v ∧
    grid x (e+degree x) (halves (stride x) (first x) (degree x) z).2 u v =
        grid x e z ((1+u)/2) v := by
  have hl : ∀ j, j ≤ degree (!x) → Line (degree x) (stride x) (first x) (stride (!x)*j) := by
    cases x
    · simpa only [degree,stride,first,Bool.not_false,Bool.false_eq_true,↓reduceIte,one_mul] using cols
    · exact rows
  exact ⟨congr_curve _ (fun j hj => (line_eval (hl j hj) he hz u).1),
    congr_curve _ (fun j hj => (line_eval (hl j hj) he hz u).2)⟩

theorem leaf_grid {x : Bool} {e z : ℕ} (he : e < w) (h : leaf e z = true)
    {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) : 0 ≤ grid x e z u v := by
  apply curve_nn hv
  intro j hj
  apply curve_nn hu
  intro i hi
  unfold entry
  apply sub_nonneg.mpr
  rw [le_div_iff₀ (by positivity),one_mul]
  have lt : stride (!x)*j + stride x*i < 60 := by
    cases x <;> simp [degree,stride] at * <;> omega
  exact_mod_cast leaf_pos he h _ lt

theorem check_sound {n : ℕ} {x : Bool} {e z : ℕ} (h : check n x e z = true)
    {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) : 0 ≤ grid x e z u v := by
  induction n generalizing x e z u v with
  | zero =>
    simp only [check,Bool.and_eq_true,Nat.blt_eq] at h
    exact leaf_grid h.1 h.2 hu hv
  | succ n ih =>
    simp only [check,Bool.and_eq_true,Nat.blt_eq,Bool.or_eq_true] at h
    have he : e + degree x < w := h.1
    rcases h.2 with hh|⟨⟨hz,ha⟩,hb⟩
    · exact leaf_grid (by omega) hh hu hv
    have hs := safe_small (by omega : e < w) hz
    rcases le_total u (1/2) with h1|h1
    · rw [← show 2*u/2=u by ring, ← (grid_split he hs _ _).1,swap_grid]
      exact ih ha hv ⟨by linarith [hu.1],by linarith⟩
    · rw [← show (1+(2*u-1))/2=u by ring, ← (grid_split he hs _ _).2,swap_grid]
      exact ih hb hv ⟨by linarith,by linarith [hu.2]⟩

def lower (z : ℕ) (u v : ℝ) := 64*grid true 70 z u v
theorem root_sound {z : ℕ} (h : root z = true) {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1)
    (hv : 0 ≤ v ∧ v ≤ 1) : 0 ≤ lower z u v :=
  mul_nonneg (by norm_num) (check_sound (n:=20) (x:=true) (e:=70) h hu hv)
end T31.Ball.Bern
