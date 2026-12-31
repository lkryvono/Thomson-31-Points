module
public import T31.Pays16

@[expose] public section
namespace T31.Lanes
open Speed
noncomputable section

def center (f : Bool) (W : ℕ) :=
  Nat.div (Nat.add (at64 W 0) (at64 W (if f then 5 else 7))) 2
def radius (f : Bool) (W : ℕ) :=
  minus (at64 W (if f then 5 else 7)) (center f W)
def near (m d u : ℕ) :=
  Nat.ble (Nat.add (Nat.add C C) u) (Nat.add m d) && Nat.ble m (Nat.add u d)
def bank (f : Bool) (W : ℕ) :=
  let m := center f W
  let d := radius f W
  Nat.ble C m && Nat.ble C d &&
    every (fun u => near m d (wt W u)) (if f then 6 else 8)

theorem closeWeight {m d u : ℕ} (h : near m d u = true) {a : ℝ} (t : Face.P16.S*a = u) :
    |a-Fix.v m| ≤ Fix.v d := by
  rw [near,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
  have x : C+C+u ≤ m+d := h.1
  have y : m ≤ u+d := h.2
  have hx : (C:ℝ)+C+u ≤ (m:ℝ)+d := by exact_mod_cast x
  have hy : (m:ℝ) ≤ (u:ℝ)+d := by exact_mod_cast y
  change Fix.sc*a = _ at t
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ Fix.pos
    rw [neg_mul,sub_mul,Fix.v_cast,Fix.v_cast]
    linarith only [t,hy]
  · apply le_of_mul_le_mul_right _ Fix.pos
    rw [sub_mul,Fix.v_cast,Fix.v_cast]
    linarith only [t,hx]

variable {f : Bool} {N W n T i j : ℕ}
theorem bank_sound (h : bank f W = true) :
    0 ≤ Fix.v (center f W) ∧ 0 ≤ Fix.v (radius f W) ∧
    ∀ u, u < (if f then 6 else 8) → near (center f W) (radius f W) (wt W u) = true := by
  simp only [bank,Bool.and_eq_true,Nat.ble_eq] at h
  exact ⟨Fix.nonneg h.1.1,Fix.nonneg h.1.2,all_true h.2⟩

theorem upper_lt (h : inputOK f N W T n) (hi : i<n) (hj : j<3) :
    upperNib (row T i) j < if f then 6 else 8 := by
  cases f
  · exact (show InRange N W (row T i) j from h j hj i hi).1
  · exact (show InFold (row T i) j from h j hj i hi).1

theorem closeWtAt {a : ℝ} (h : inputOK f N W T n) (hi : i<n) (hj : j<3)
    (b : bank f W = true) (t : Face.P16.S*a = wtAt W (row T i) j) :
    |a-Fix.v (center f W)| ≤ Fix.v (radius f W) :=
  closeWeight ((bank_sound b).2.2 _ (upper_lt h hi hj)) t
end
end T31.Lanes
