module
public import T31.RimReach13
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane Deny G16.Speed T31 T31.One.Lane Bridge Words
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
def Rail.Sorted (g : Rail) := ∀ i j, i ≤ j → j ≤ g.n → g.h i ≤ g.h j
variable {g : Rail} {r : Roll} {y z x l u : Nat} {s : Sector}
structure Nearby (g : Rail) (i : Nat) (r : ℝ) : Prop where
  bound : i < g.n
  around : (g.square i).inside (sq r)
  brief : r<0.850 → i<g.short

theorem shrink (e : g.Sorted) (a : (g.square x).inside (sq s.r))
    (p : l≤x) (q : x<u) (b : u≤g.n) (k : ℕ) :
    (g.gap l u k).inside (sq s.r) := by
  have m : (g.h (l-1):ℝ) ≤ g.h (x-1) := by exact_mod_cast e (l-1) (x-1) (by omega) (by omega)
  have n : (g.h (x+1):ℝ) ≤ g.h u := by exact_mod_cast e (x+1) u (by omega) b
  exact ⟨le_trans m a.1,le_trans a.2 n⟩

theorem consistent (S : Physical s) (e : g.Sorted) (a : Nearby g x s.r)
    (b : Nearby g y s.u) (c : Nearby g z s.v)
    (p : l≤x) (q : x<u) (h : u≤g.n) (k : ℕ) :
    test (g.square y) (g.square z) (g.gap l u k) ≠ true := by
  intro t
  have r := denied t b.around c.around (shrink e a.around p q h k)
  rw [←Deny.cyclic,scaled] at r
  exact (not_lt.mpr (mul_nonneg (by positivity) S.height)) r

theorem locate (S : Physical s) (e : g.Sorted) (a : Nearby g x s.r)
    (b : Nearby g y s.u) (c : Nearby g z s.v)
    {n T : Nat} (h : check g r y z n l T=true)
    (bound : l ≤ x) (hi : x < g.high y z)
    (short : g.short ≤ g.n) :
    ∃ page slot, Positioned r g.n y z x page slot := by
  have lim : g.high y z ≤ g.n := by unfold Rail.high;cases (_ || _) <;> first | exact short | exact le_rfl
  have stop {j u v : Nat} (pass : check g r y z j u v=true) : u≤g.high y z := by
    induction j generalizing u v with
    | zero => rw [check] at pass;exact (Nat.beq_eq.mp pass).le
    | succ j ih =>
      rw [check] at pass
      exact le_trans (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp pass).1).1).le (ih (Bool.and_eq_true_iff.mp pass).2)
  induction n generalizing l T with
  | zero => rw [check] at h;have := Nat.beq_eq.mp h;omega
  | succ n ih =>
    rw [check] at h
    obtain ⟨z1,z2⟩ := Bool.and_eq_true_iff.mp h
    have z3 := (Bool.and_eq_true_iff.mp z1).2
    let u := Nat.land T 511
    by_cases q : x<u
    · cases tf : T.testBit 9 <;> rw [tf] at z3
      · exact (consistent S e a b c bound q (le_trans (stop z2) lim) _ z3).elim
      · exact ⟨_,hit z3 b.bound bound q⟩
    · exact ih z2 (by omega)

theorem read (S : Physical s) (e : g.Sorted) (short : g.short ≤ g.n)
    (h : Covered g r 0 (g.n*g.n))
    (a : Nearby g x s.r) (b : Nearby g y s.u) (c : Nearby g z s.v) :
    ∃ page slot, Positioned r g.n y z x page slot := by
  have low := b.bound
  have k : g.n*z+y < g.n*g.n := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left g.n c.bound)
    rw [Nat.mul_succ];omega
  obtain ⟨n,T,p⟩ := h _ (Nat.zero_le _) k
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt low,Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt low,Nat.add_zero] at p
  apply locate S e a b c p (Nat.zero_le _) _ short
  unfold Rail.high
  cases t : (Nat.blt y g.short || Nat.blt z g.short) with
  | true => exact a.bound
  | false =>
    rcases S.short with hx|hy|hz
    · exact a.brief hx
    · simp [Nat.blt_eq.mpr (b.brief hy)] at t
    · simp [Nat.blt_eq.mpr (c.brief hz)] at t
end G16.Zone
end
