module
public import T31.Pack13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CAP Lanes
noncomputable section

theorem stride (w m : ℕ) (h : 0<w) :
    G.strideOnes w m = packSum w m (fun _ => 1) := CAP.ones_eq _ _ h

theorem flatten {d m n : ℕ} (f : ℕ → ℕ) (hm : 0<m) (h : ∀ i<n, f i < 2^(d*m)) :
    packSum (d*m) n f = packSum d (m*n) (fun j => slot d (f (j/m)) (j%m)) := by
  rw [← packSum_slot d (m*n) (packSum (d*m) n f) (by rw [← Nat.mul_assoc]; exact packSum_lt _ _ _ h)]
  apply packSum_congr
  intro j hj
  have t := (Nat.div_lt_iff_lt_mul hm).mpr (show j<n*m by rw [mul_comm];exact hj)
  have e := inner (packSum (d*m) n f) d m (j/m) (j%m) (Nat.mod_lt _ hm)
  rw [Nat.div_add_mod,slot_packSum _ _ _ h _ t] at e
  exact e.symm

theorem extract {m n : ℕ} (x b : ℕ) (h : b+96≤96*m) :
    (x >>> b) &&& (G.strideOnes (96*m) n * CAP.mask 96) =
      packSum (96*m) n (fun j => G.get (x >>> b) (m*j)) := by
  rw [stride _ _ (by omega),mask_eq,mul_comm,← packSum_const,column _ h]
  apply packSum_congr
  intro j _
  apply Nat.eq_of_testBit_eq
  intro k
  change _ = (slot 96 (x >>> b) (m*j)).testBit k
  simp only [slice_bit,slot_bit,Nat.testBit_shiftRight]
  by_cases e : k<96
  · have a : b+k<96*m := by omega
    simp [e,a,Nat.mul_assoc]
    congr 1;omega
  · simp [e]

theorem spread_lo (x : ℕ) :
    let u := x &&& CAP.mask 4512
    let v := u * G.strideOnes 4512 47
    v &&& (G.strideOnes 4608 47 * CAP.mask 96) = packSum 4608 47 (G.get x) := by
  let u := x &&& CAP.mask 4512
  let v := G.replicateRows u 47 47
  have h : Short 47 u := by
    unfold u Short; rw [mask_eq,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have e := extract (m:=48) (n:=47) v 0 (by decide)
  rw [Nat.shiftRight_zero] at e
  refine e.trans ?_
  apply packSum_congr
  intro i hi
  have q : ∀ i<47*47, G.get u (i%47) < 2^96 := fun i _ => slot_lt 96 _ _
  change slot 96 v (48*i) = slot 96 x i
  rw [show v = _ from spread_repeat (n:=47) (by decide) h,
    slot_packSum _ _ _ q _ (by omega),show 48*i%47 = i by omega]
  change slot 96 (x &&& CAP.mask 4512) i = _
  rw [mask_eq,Nat.and_two_pow_sub_one_eq_mod]
  exact slot_mod 96 x 47 i hi

theorem append {w n : ℕ} {a : ℕ → ℕ} (h : ∀ i<n, a i < 2^w) :
    packSum w n a ||| a n <<< (w*n) = packSum w (n+1) a := by
  rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (packSum_lt w n a h),Nat.shiftLeft_eq,
    add_comm,packSum,packSum,Finset.sum_range_succ]

theorem spread (x : ℕ) : G.spread x = packSum 4608 48 (G.get x) := by
  let u := x &&& CAP.mask 4512
  let v := u * G.strideOnes 4512 47
  change (v &&& (G.strideOnes 4608 47 * CAP.mask 96)) ||| (G.get x 47 <<< (4608*47)) = _
  have e : v &&& (G.strideOnes 4608 47 * CAP.mask 96) = packSum 4608 47 (G.get x) := spread_lo _
  rw [e]
  exact append (n:=47) (w:=4608) (a:=G.get x) (fun _ _ =>
    (slot_lt 96 _ _).trans (Nat.pow_lt_pow_right (by decide) (by decide)))

theorem byRow {n : ℕ} (f : ℕ → ℕ) (h : ∀ i<n, f i < 2^96) :
    packSum 4608 n f * G.ones 48 = packSum 96 (48*n) (fun i => f (i/48)) := by
  let q := fun i => G.ones 48 * f i
  have u : ∀ i<n, q i < 2^(96*48) := by
    intro i hi
    rw [show q i = _ from scalar 48 (f i)]
    exact packSum_lt _ _ _ (fun _ _ => h i hi)
  rw [mul_comm,← packSum_mul,flatten (d:=96) (m:=48) q (by decide) u]
  apply packSum_congr
  intro j hj
  dsimp only [q]
  rw [scalar,slot_packSum _ _ _ (fun _ _ => h _ (by omega : j/48<n)) _ (by omega)]
theorem byRow_eq (x : ℕ) :
    G.byRow x = packSum 96 2304 (fun i => G.get x (i/48)) := by
  change G.spread x * G.ones 48 = _
  rw [spread]
  exact byRow (G.get x) (fun _ _ => slot_lt ..)
end
end T31.Words
