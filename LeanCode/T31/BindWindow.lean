module
public import T31.BindCode

@[expose] public section
namespace T31.Labels.Bind
open Face Lanes CAP
noncomputable section
set_option maxHeartbeats 850000

def window (T x : ℕ) :=
  (T >>> (96*(64824-tet (x+1)))) % (1 <<< (96*tri (x+1)))
def slotIx (x y z : ℕ) := tri (x+1)-1-(tri y+z)

theorem read_window (T x y z : ℕ) (u : x<72) (v : y≤x) (w : z≤y) :
    row (window T x) (slotIx x y z) = readRow false T (71-x) (71-y) (71-z) := by
  have sm : tri (y+1) ≤ tri (x+1) := Lanes.tri_mono (Nat.succ_le_succ v)
  have bd : tet (x+1) ≤ 64824 := (tet_mono (Nat.succ_le_succ (show x≤71 by omega))).trans triple_count.1.le
  have sy := tri_succ y
  have st : tet (x+1) = tet x + tri (x+1) := rfl
  have lt : slotIx x y z < tri (x+1) := by unfold slotIx;omega
  unfold readRow row window
  rw [Nat.shiftLeft_eq,one_mul,slot_mod _ _ _ _ lt,Nat.shiftRight_eq_div_pow,slot_div]
  congr 1
  change _ = indexOf 72 _ _ _
  unfold indexOf Lanes.rank slotIx
  rw [triple_count.1,show 72-1-(71-x)=x by omega,show 72-1-(71-y)=y by omega,show 72-1-(71-z)=z by omega]
  omega

def piece (b : ℕ → ℕ) (T x y z : ℕ) :=
  let n := Labels.rank (71-x) (71-y) (71-z)
  Nat.ble ((b (n/1024) >>> (44*(n%1024)))%17592186044416)
    (word (row (window T x) (slotIx x y z))+8727373545472)
def part (b : ℕ → ℕ) (T x : ℕ) :=
  every (fun y => every (piece b T x y) (y+1)) (x+1)

theorem check_of_part {b : ℕ → ℕ} {T : ℕ} (p : every (part b T) 72 = true) :
    every (test b T) 72 = true := by
  have aux {a : ℕ → Bool} {n : ℕ} (h : ∀ i, i<n → a i = true) : every a n = true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [every,h _ (by omega),ih (fun i hi => h i (by omega))]
      rfl
  apply aux
  intro x hx
  apply aux
  intro y hy
  apply aux
  intro z hz
  have e := point (point (point p x hx) y hy) z hz
  unfold piece at e
  rw [read_window _ _ _ _ hx (by omega) (by omega)] at e
  exact e
end
end T31.Labels.Bind

-- The local theorem audit includes private lemmas.
