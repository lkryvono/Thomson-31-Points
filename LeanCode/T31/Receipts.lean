module
public import T31.Totals15
public import T31.Fold31

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Slip
open CaseGeometry Face Assembly Rims Redis Census Finset
noncomputable section

/-- Fixed width, in order: color, 11 letters (last 3 wrap), raw charge,
adjusted charge, absolute score offset by 2^42, selected tag.
All charges are units 10^-9. Score and degree floor are 10^-10 ticks. -/
def letter (w n : ℕ) := Speed.field w 4 (n+1)
def center (w : ℕ) := w%16
def raw (w : ℕ) := Speed.field w 48 1
def charge (w : ℕ) := Speed.field w 48 2
def score (w : ℕ) := (Speed.field w 48 3 : ℤ)-4398046511104
def tag (w : ℕ) := Speed.field w 8 24

def sum (f : ℕ → ℤ) : ℕ → ℤ
 | 0 => 0
 | k+1 => sum f k + f k
theorem sum_eq (f : ℕ → ℤ) (n : ℕ) : sum f n = ∑ i ∈ range n, f i := by
  induction n <;> simp [sum, *, sum_range_succ]

def move (d : Data) (w : ℕ) (i : ℕ) :=
  d.Z (center w) (letter w i) (letter w (i+1)) (letter w (i+2)) (letter w (i+3))
def pay (low : ℕ → ℤ) (w : ℕ) :=
  decide (10*(raw w:ℤ)+low (center w) ≤ score w)
def shifted (d : Data) (low : ℕ → ℤ) (w : ℕ) :=
  pay low w && decide ((charge w:ℤ) + d.low (center w) ≤
    (raw w:ℤ) + sum (move d w) (center w+4))
def fpAt (d : FP.Tags) (w i : ℕ) :=
  d.C (tag w) (letter w (i+1)) (letter w (i+2)) +
  d.D (tag w) (letter w (i+1)) (letter w (i+2)) (letter w i)
def folded (d : FP.Tags) (q low : ℕ → ℤ) (w : ℕ) :=
  Nat.blt (tag w) d.m && Nat.beq (d.H (tag w)) (center w) &&
    decide (10*(charge w:ℤ)+low (center w) ≤
      q (d.L (tag w)) + sum (fpAt d w) (center w+4))

def batch (f : ℕ → Bool) (x n : ℕ) :=
  Lanes.every (fun i => f (Speed.field x 200 i)) n
theorem at_row {f : ℕ → Bool} {x n j : ℕ} (h : batch f x n = true) (l : j<n) :
    f (Speed.field x 200 j) = true := Lanes.all_true h j l

variable {Y : Config} {A : Faceted Y} {i : T31.Label} {v : ℕ → T31.Label}
variable {w : ℕ} {low : ℕ → ℤ}
structure Seen (A : Faceted Y) (i : T31.Label) (w : ℕ) (v : ℕ → T31.Label) : Prop where
  wheel : Wheel A i v
  mid : center w = color A i
  num : center w+4 = deg A i
  letters : ∀ j, j<deg A i+3 → letter w j = color A (v j)

theorem shift_at {d : Data} (bound : shifted d low w = true) (s : Seen A i w v) :
    10*(raw w:ℤ)+low (color A i) ≤ score w ∧
    (charge w:ℤ) + d.low (color A i) ≤ (raw w:ℤ) + d.adjust A (color A) i := by
  simp only [shifted,pay,Bool.and_eq_true,decide_eq_true_eq,sum_eq,s.mid] at bound
  refine ⟨bound.1,?_⟩
  rw [Data.wheel d s.wheel]
  have z : ∑ j ∈ range (color A i+4), move d w j = ∑ j ∈ range (deg A i),
      d.Z (color A i) (color A (v j)) (color A (v (j+1))) (color A (v (j+2))) (color A (v (j+3))) := by
    rw [← s.mid,s.num,s.mid]
    refine sum_congr rfl fun j hj => ?_
    have a := mem_range.mp hj
    unfold move
    rw [s.mid,s.letters j (by omega),s.letters (j+1) (by omega),
      s.letters (j+2) (by omega),s.letters (j+3) (by omega)]
  exact bound.2.trans_eq (congrArg ((raw w:ℤ)+·) z)

theorem fp_at {d : FP.Tags} {f : FP.Fold} (bound : folded d f.Q low w = true)
    (s : Seen A i w v) :
    tag w<d.m ∧ d.H (tag w)=color A i ∧
    10*(charge w:ℤ)+low (color A i) ≤ d.star A f (color A) i (tag w) := by
  simp only [folded,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,decide_eq_true_eq,sum_eq,s.mid] at bound
  refine ⟨bound.1.1,bound.1.2,?_⟩
  unfold FP.Tags.star
  apply bound.2.trans_eq
  congr 1
  let G := fun j => d.C (tag w) (color A j) (color A (A.atlas.turn j i)) +
    d.D (tag w) (color A j) (color A (A.atlas.turn j i)) (color A (A.atlas.turn i j))
  have eq : ∑ j ∈ A.neighbors i, G j = ∑ j ∈ range (deg A i), G (v (j+1)) := by
    exact_mod_cast s.wheel.collect (fun j => (G j:ℝ))
  rw [eq,← s.mid,s.num]
  apply sum_congr rfl
  intro j hj
  have a := mem_range.mp hj
  unfold fpAt G
  rw [s.letters j (by omega),s.letters (j+1) (by omega),s.letters (j+2) (by omega),
    s.wheel.next,s.wheel.back]
end
end T31.Slip

-- The local theorem audit includes private lemmas.
