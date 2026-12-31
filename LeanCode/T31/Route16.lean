module
public import Mathlib.Tactic.IntervalCases
public import T31.Certificates.Lookup.Lookup16
public import T31.Ge16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open CAP Speed
noncomputable section

def base (j : ℕ) := Nat.add 48 (Nat.mul j 8)
def low (x j : ℕ) := cut x (base j) 4
def upperNib (x j : ℕ) := cut x (Nat.add (base j) 4) 4
def word (x : ℕ) := cut x 0 48
def row (x j : ℕ) := slot 96 x j
def edge (x j : ℕ) := 9*upperNib x j+low x j
def fold (x j : ℕ) := 6*upperNib x j+low x j
def route (x j : ℕ) := low x j+5-upperNib x j
def pos (N j k : ℕ) := F.node N (Nat.add (Nat.mul j 3) k)
def cash (N W x j k : ℕ) := trg (pos N j k) (low x j) - adj W (upperNib x j)
def extra (N x j k : ℕ) := F.transfer (pos N j k) (route x j)
def wtAt (W x j : ℕ) := wt W (upperNib x j)

def InRange (N W x j : ℕ) :=
  upperNib x j < 8 ∧ low x j < 9 ∧
  ∀ k, k<3 → adj W (upperNib x j) ≤ trg (pos N j k) (low x j)
def InFold (x j : ℕ) := upperNib x j < 6 ∧ low x j < 6

variable {N W n T j k : ℕ}

theorem loCol (n T : ℕ) (hj : j<3) :
    F.col n T (base j) 4 = packSum 96 n (fun i => low (row T i) j) :=
  col T (by change 48+j*8+4 ≤ 96; omega)
theorem hiCol (n T : ℕ) (hj : j<3) :
    F.col n T (Nat.add (base j) 4) 4 = packSum 96 n (fun i => upperNib (row T i) j) :=
  col T (by change 48+j*8+4+4 ≤ 96; omega)

theorem weightAt (hj : j<3) (h : ∀ i<n, InRange N W (row T i) j) :
    (F.axis N W n T j).w = packSum 96 n (fun i => wtAt W (row T i) j) := by
  simp only [F.axis,wtAt]; exact weight W 8 (hiCol n T hj) (by decide) (fun i hi => (h i hi).1)

theorem splitFee (d : ℕ → ℕ) (u w : ℕ) (hk : k<3) :
    (F.Axis.mk w (Nat.sub (d 0) u) (Nat.sub (d 1) u) (Nat.sub (d 2) u)).fee k =
      d k - u := by interval_cases k <;> rfl

theorem feeAt (hj : j<3) (hk : k<3) (h : ∀ i<n, InRange N W (row T i) j) :
    (F.axis N W n T j).fee k = packSum 96 n (fun i => cash N W (row T i) j k) := by
  have a : (F.axis N W n T j).fee k =
      F.gains n (pos N j k) (F.col n T (base j) 4) 9 -
      F.charge n W (F.col n T (Nat.add (base j) 4) 4) 8 := by
    simp only [F.axis]
    exact splitFee (fun k => F.gains n (pos N j k) (F.col n T (base j) 4) 9)
      (F.charge n W (F.col n T (Nat.add (base j) 4) 4) 8)
      (F.weigh n W (F.col n T (Nat.add (base j) 4) 4) 8) hk
  rw [a,gain _ (loCol n T hj) (fun i hi => (h i hi).2.1),
    adjust _ (hiCol n T hj) (fun i hi => (h i hi).1)]
  exact packSum_sub _ _ _ _ (fun i hi => (h i hi).2.2 k hk)

theorem weightFold (hj : j<3) (h : ∀ i<n, InFold (row T i) j) :
    (Pilot.F.axis N W n T j).w = packSum 96 n (fun i => wtAt W (row T i) j) := by
  have same : ∀ m, Pilot.F.weigh n W (F.col n T (Nat.add (base j) 4) 4) m =
      F.weigh n W (F.col n T (Nat.add (base j) 4) 4) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Pilot.F.weigh,F.weigh,ih]; rfl
  simp only [Pilot.F.axis,wtAt]; exact (same 6).trans (weight W 6 (hiCol n T hj) (by decide) (fun i hi => (h i hi).1))

theorem feeFold (hj : j<3) (hk : k<3) (h : ∀ i<n, InFold (row T i) j) :
    (Pilot.F.axis N W n T j).fee k = packSum 96 n (fun i => extra N (row T i) j k) := by
  let t := F.col n T (base j) 4 + 5*F.ones n - F.col n T (Nat.add (base j) 4) 4
  have a : (Pilot.F.axis N W n T j).fee k = Pilot.F.gains n (pos N j k) t 11 := by
    interval_cases k <;> rfl
  have e : t = packSum 96 n (fun i => route (row T i) j) := by
    unfold t
    rw [loCol _ _ hj,hiCol _ _ hj,mul_comm 5,times_ones,← packSum_add]
    exact packSum_sub _ _ _ _ (fun i hi => by have := (h i hi).1; omega)
  rw [a]
  exact wideGain _ e (fun i hi => by have := (h i hi).2; unfold route; omega)
end
end T31.Lanes
