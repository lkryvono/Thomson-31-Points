module
public import T31.Paid13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CAP Lanes
noncomputable section

def line (B k x : ℕ) := (G.slope B k:ℝ)/10000000*x + money (G.bias B k)
def goodLine (B k : ℕ) := Nat.blt (G.slope B k) (2^47) && Nat.blt (G.bias B k) (2^47)
def guarded (B n : ℕ) := (List.range n).all (goodLine B)
theorem good {B k n : ℕ} (h : guarded B n = true) (hk : k<n) :
    G.slope B k < 2^47 ∧ G.bias B k < 2^47 := by
  simp only [guarded,List.all_eq_true,List.mem_range,goodLine,Bool.and_eq_true,Nat.blt_eq] at h
  exact h k hk

theorem upper47 {x y : ℕ} (hx : x<2^47) (hy : y<2^47) : x*y < 2^94 := by
  have t := Nat.mul_le_mul (Nat.le_of_lt_succ (show x<(2^47-1)+1 by omega)) hy.le
  omega

variable {B X L n k i : ℕ}

theorem env (h : G.env X B L n = true) (hk : k<n) :
    G.allGE 972 (G.slope B k * X + G.ones 972*(10000000*G.bias B k)) (10000000*L) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [G.env,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|e
    · exact h.1
    · exact ih h.2 e

theorem rim (h : G.env X B L n = true) (hx : Small 972 X) (hl : Small 972 L)
    (g : guarded B n = true) (hk : k<n) (hi : i<972) :
    money (G.get L i) ≤ line B k (G.get X i) := by
  obtain ⟨p,q⟩ := good g hk
  have f : G.slope B k * X + G.ones 972*(10000000*G.bias B k) =
      packSum 96 972 (fun j => G.slope B k * G.get X j + 10000000*G.bias B k) := by
    rw [packSum_add,packSum_mul,← rep hx.1,scalar]
  have z : 10000000*L = packSum 96 972 (fun j => 10000000*G.get L j) := by
    rw [packSum_mul,← rep hl.1]
  have a := all_le f z (fun j hj => by have := upper47 p (hx.2 j hj);omega)
    (fun j hj => by have := hl.2 j hj;omega) (env h hk) i hi
  have y : (10000000:ℝ)*G.get L i ≤ G.slope B k * (G.get X i:ℝ) + 10000000*G.bias B k := by exact_mod_cast a
  unfold line money
  linarith only [y]

theorem wide (x n : ℕ) :
    G.wide6 x n = packSum 15552 n (fun j => G.get x (n-1-j)) := by
  induction n with
  | zero => rw [packSum_zero];rfl
  | succ n ih =>
    change G.get x n + (G.wide6 x n <<< 15552) = _
    rw [packSum_succ,ih]
    simp only [Nat.succ_sub_one,Nat.sub_zero,Nat.add_eq,Nat.shiftLeft_eq,mul_comm _ (2^15552)]
    congr 2
    exact packSum_congr _ _ (fun j _ => by rw [show n-1-j=n-(j+1) by omega])
theorem sixRows (x : ℕ) :
    G.wide6 x 6 * G.ones 162 = packSum 96 972 (fun i => G.get x (5-i/162)) := by
  let f := fun j => G.get x (6-1-j)
  let q := fun i => G.ones 162 * f i
  have h : ∀ i<6, f i < 2^96 := fun _ _ => slot_lt ..
  have u : ∀ i<6, q i < 2^(96*162) := by
    intro i hi
    rw [show q i = _ from scalar 162 (f i)]
    exact packSum_lt _ _ _ (fun _ _ => h i hi)
  rw [wide,mul_comm,← packSum_mul,flatten (d:=96) (m:=162) q (by decide) u]
  apply packSum_congr
  intro j hj
  dsimp only [q]
  rw [scalar,slot_packSum _ _ _ (fun _ _ => h _ (by omega : j/162<6)) _ (by omega)]
end
end T31.Words
