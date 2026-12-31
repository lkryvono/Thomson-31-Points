module
public import T31.NodeValue9
@[expose] public section
namespace T31.Node
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

-- Point index 81*i+9*j+k. Heights encode H+1+the maximum penalty, rounded up.
def entry9 (s i : Nat) := Nat.mod (Nat.shiftRight s (Nat.mul 64 i)) 18446744073709551616
def test9 (s H n i : Nat) := Nat.ble
  (Nat.add 604462909807314587353088 (Nat.mul n (entry9 H i)))
  (Nat.add (Nat.shiftLeft (entry9 s i) 16) (Nat.shiftLeft n 56))

def eight9 (s H n i : Nat) :=
  test9 s H n i && test9 s H n (i+1) && test9 s H n (i+9) && test9 s H n (i+10) &&
  test9 s H n (i+81) && test9 s H n (i+82) && test9 s H n (i+90) && test9 s H n (i+91)

def beta9 (s H : Nat) : List (Nat × Nat) → Nat
 | [] => 0
 | (i,n)::l => Nat.lor (bif eight9 s H n i then Nat.shiftLeft 1 i else 0) (beta9 s H l)

theorem beta9_ok {s H i : ℕ} {l : List (ℕ × ℕ)} (b : (beta9 s H l).testBit i = true) :
    ∃ n, eight9 s H n i = true := by
  induction l with
  | nil => simp [beta9] at b
  | cons p l ih =>
    obtain ⟨j,n⟩ := p
    change ((bif eight9 s H n j then 1 <<< j else 0) ||| (beta9 s H l)).testBit i = true at b
    rw [Nat.testBit_or,Bool.or_eq_true] at b
    rcases b with b|b
    · by_cases h : eight9 s H n j = true
      · have : j=i := by simpa [h,Nat.shiftLeft_eq,Nat.testBit_two_pow] using b
        exact ⟨n,this ▸ h⟩
      simp [h] at b
    exact ih b

theorem eight9_ok {s H n i j k x y z : ℕ} (p : eight9 s H n (81*i+9*j+k) = true)
    (u : x<2) (v : y<2) (w : z<2) :
    test9 s H n (81*(i+x)+9*(j+y)+(k+z)) = true := by
  simp only [eight9,Bool.and_eq_true] at p
  rw [show 81*(i+x)+9*(j+y)+(k+z)=81*i+9*j+k+(81*x+9*y+z) by omega]
  interval_cases x <;> interval_cases y <;> interval_cases z
  · exact p.1.1.1.1.1.1.1
  · exact p.1.1.1.1.1.1.2
  · exact p.1.1.1.1.1.2
  · exact p.1.1.1.1.2
  · exact p.1.1.1.2
  · exact p.1.1.2
  · exact p.1.2
  · exact p.2

theorem zero9_ok {s i : ℕ} (h : s.testBit (64*i+63) = true) (H : ℕ) :
    test9 s H 0 i = true := by
  have a : (entry9 s i).testBit 63 = true := by
    change ((s >>> (64*i)) % 2^64).testBit 63 = true
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,h];rfl
  have b : 2^63 ≤ entry9 s i := le_of_not_gt (fun l => by rw [Nat.testBit_lt_two_pow l] at a; contradiction)
  change Nat.ble (604462909807314587353088 + 0*entry9 H i) ((entry9 s i <<< 16)+(0 <<< 56)) = true
  rw [Nat.ble_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  omega

noncomputable section
def cash9 (s i : ℕ) : ℝ := ((entry9 s i:ℝ)-2^63)/2^56
def over9 (e i : ℕ) : ℝ := (entry9 e i:ℝ)/2^56 - 1
def ratio9 (n : ℕ) : ℝ := (n:ℝ)/65536

theorem test9_sound {s e i n : ℕ} (p : test9 s e n i = true) :
    ratio9 n * over9 e i ≤ cash9 s i := by
  change Nat.ble (604462909807314587353088 + n*entry9 e i)
    ((entry9 s i <<< 16)+(n <<< 56)) = true at p
  rw [Nat.ble_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq] at p
  have h := Nat.cast_le (α:=ℝ) |>.mpr p
  push_cast at h
  unfold ratio9 over9 cash9
  linarith only [h]

theorem test9_fee {s e i n : ℕ} {A B C : ℝ} (p : test9 s e n i = true)
    (a : C ≤ over9 e i) (b : A + cash9 s i ≤ B) :
    A + ratio9 n * C ≤ B := by
  have t : 0 ≤ ratio9 n := by unfold ratio9; positivity
  exact le_trans (add_le_add_right ((mul_le_mul_of_nonneg_left a t).trans (test9_sound p)) A) b

end
end T31.Node
