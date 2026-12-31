module
public import T31.LabelBridge
public import T31.Contract16

@[expose] public section

/-! Binding of the lexicographic 96-bit records to the 44-bit records
used to evaluate a hull. Only the lower of the two prices is needed. -/
namespace T31.Labels.Bind
open Face Lanes
noncomputable section
set_option maxHeartbeats 850000

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

theorem point {f : ℕ → Bool} {n : ℕ} (a : every f n = true) (i : ℕ) (h : i<n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at a
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · exact e.symm ▸ a.1
    exact ih a.2 e

def compare (b : ℕ → ℕ) (T i j k : ℕ) :=
  let n := Labels.rank i j k
  Nat.ble ((b (n/1024) >>> (44*(n%1024)))%17592186044416)
    (word (readRow false T i j k) + 8727373545472)

def test (b : ℕ → ℕ) (T : ℕ) (x : ℕ) :=
  every (fun y => every (fun z => compare b T (71-x) (71-y) (71-z)) (y+1)) (x+1)

theorem comparison {b : ℕ → ℕ} {T : ℕ}
    (pass : every (test b T) 72 = true) (i j k : ℕ)
    (ij : i ≤ j) (jk : j ≤ k) (hk : k < 72) :
    packed b i j k ≤ prices false T i j k := by
  have x := point pass (71-i) (by omega)
  have y := point x (71-j) (by omega)
  have z := point y (71-k) (by omega)
  rw [show 71-(71-i) = i by omega,show 71-(71-j) = j by omega,
    show 71-(71-k) = k by omega] at z
  have r := Nat.le_of_ble_eq_true z
  simp only [prices,P16.normalize,ij,jk,if_true,Lanes.target,bias,Bool.false_eq_true,if_false,packed]
  have g := Int.ofNat_le.mpr r
  rw [Nat.cast_add] at g
  change (↑((b (Labels.rank i j k/1024) >>> (44*(Labels.rank i j k%1024)))%17592186044416):ℤ) - 8796093022208 ≤ _
  norm_num at g ⊢
  linarith only [g]

theorem transfer {b : ℕ → ℕ} {P : Rates} {p : Price} {t : Functions}
    {W T : ℕ} (form : P.price = packed b)
    (w : ∀ i, i<8 → P.W i = Axes.wage W i)
    (pass : every (test b T) 72 = true)
    (raw : TableOK ⟨P.base,Axes.wage W,P.B,prices false T⟩ p t) :
    TableOK P p t := by
  refine TableOK.of_packed (t:=prices false T) form raw.harmonic raw.baseline raw.bounded ?_ ?_
  case refine_2 => rw [form];exact comparison pass
  intro i j k hi hj hk r u v d
  simp only [P16.score,P16.corner,w (i/9) (by omega),
    w (j/9) (by omega),w (k/9) (by omega)]
  exact raw.cells _ _ _ hi hj hk r u v d
end
end T31.Labels.Bind

-- The local theorem audit includes private lemmas.
