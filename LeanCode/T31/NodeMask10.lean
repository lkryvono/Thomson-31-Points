module
public import T31.NodeCube10
@[expose] public section
namespace T31.Node
open T31.One Lane Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 600

def select10 (P : Box10) (n : ℕ) : Box10 := fun i j k => if P i j k = n then 2^64-1 else 0
def axI : Box10 := fun i _ _ => i
def axJ : Box10 := fun _ j _ => j
def axK : Box10 := fun _ _ k => k

theorem single10 (s a : ℕ) {n : ℕ} (h : n<9) :
    line s (fun i => if i=n then a else 0) = (2^(64*s))^n*a := by
  simp [line,pack,mul_ite,h]

def selI (n : ℕ) := ((2^(64*81))^n*(rep (64*9) 9 * (rep (64*1) 9 * (2^64-1))))

theorem maskI (n : ℕ) (h : n<9) : selI n = cube (select10 axI n) := by
  unfold select10 axI cube plane selI
  simp only [line_const (s:=1) (by decide),line_const (s:=9) (by decide),
    line_const (s:=81) (by decide),mul_ite,mul_zero,single10 _ _ h]

theorem mi0_eq : Node10.mi0 = selI 0 := by decide +kernel
theorem mi1_eq : Node10.mi1 = selI 1 := by decide +kernel
theorem mi2_eq : Node10.mi2 = selI 2 := by decide +kernel
theorem mi3_eq : Node10.mi3 = selI 3 := by decide +kernel
theorem mi4_eq : Node10.mi4 = selI 4 := by decide +kernel
theorem mi5_eq : Node10.mi5 = selI 5 := by decide +kernel
theorem mi6_eq : Node10.mi6 = selI 6 := by decide +kernel
theorem mi7_eq : Node10.mi7 = selI 7 := by decide +kernel
theorem mi8_eq : Node10.mi8 = selI 8 := by decide +kernel

def selJ (n : ℕ) := (rep (64*81) 9 * ((2^(64*9))^n*(rep (64*1) 9 * (2^64-1))))

theorem maskJ (n : ℕ) (h : n<9) : selJ n = cube (select10 axJ n) := by
  unfold select10 axJ cube plane selJ
  simp only [line_const (s:=1) (by decide),line_const (s:=9) (by decide),
    line_const (s:=81) (by decide),mul_ite,mul_zero,single10 _ _ h]

theorem mj0_eq : Node10.mj0 = selJ 0 := by decide +kernel
theorem mj1_eq : Node10.mj1 = selJ 1 := by decide +kernel
theorem mj2_eq : Node10.mj2 = selJ 2 := by decide +kernel
theorem mj3_eq : Node10.mj3 = selJ 3 := by decide +kernel
theorem mj4_eq : Node10.mj4 = selJ 4 := by decide +kernel
theorem mj5_eq : Node10.mj5 = selJ 5 := by decide +kernel
theorem mj6_eq : Node10.mj6 = selJ 6 := by decide +kernel
theorem mj7_eq : Node10.mj7 = selJ 7 := by decide +kernel
theorem mj8_eq : Node10.mj8 = selJ 8 := by decide +kernel

def selK (n : ℕ) := (rep (64*81) 9 * (rep (64*9) 9 * ((2^(64*1))^n*(2^64-1))))

theorem maskK (n : ℕ) (h : n<9) : selK n = cube (select10 axK n) := by
  unfold select10 axK cube plane selK
  simp only [line_const (s:=1) (by decide),line_const (s:=9) (by decide),
    line_const (s:=81) (by decide),mul_ite,mul_zero,single10 _ _ h]

theorem mk0_eq : Node10.mk0 = selK 0 := by decide +kernel
theorem mk1_eq : Node10.mk1 = selK 1 := by decide +kernel
theorem mk2_eq : Node10.mk2 = selK 2 := by decide +kernel
theorem mk3_eq : Node10.mk3 = selK 3 := by decide +kernel
theorem mk4_eq : Node10.mk4 = selK 4 := by decide +kernel
theorem mk5_eq : Node10.mk5 = selK 5 := by decide +kernel
theorem mk6_eq : Node10.mk6 = selK 6 := by decide +kernel
theorem mk7_eq : Node10.mk7 = selK 7 := by decide +kernel
theorem mk8_eq : Node10.mk8 = selK 8 := by decide +kernel

theorem select_fit (P : Box10) (n : ℕ) : BoxFit (select10 P n) := by
  intro i j k _ _ _
  unfold select10;split <;> decide

theorem tile10 (f P : Box10) (n c : ℕ) (h : BoxFit f) :
    c * (cube f &&& cube (select10 P n)) =
    cube (fun i j k => if P i j k = n then c * f i j k else 0) := by
  rw [cube_and h (select_fit _ _),cube_scale]
  apply cube_congr;intro i j k u v w
  unfold select10
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (h _ _ _ u v w)]
  simp

def combine9 (x : Node10.Side) (a : ℕ) (m : ℕ → ℕ) :=
  Node10.nine a (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) x

theorem combine9_ok {f P : Box10} (x : Node10.Side) (h : BoxFit f)
    (u : ∀ i j k, i<9 → j<9 → k<9 → P i j k < 9) :
    combine9 x (cube f) (fun n => cube (select10 P n)) =
    cube (fun i j k => zWord x (P i j k) * f i j k) := by
  change x.z0 * (cube f &&& cube (select10 P 0)) + x.z1 * (cube f &&& cube (select10 P 1)) + x.z2 * (cube f &&& cube (select10 P 2)) + x.z3 * (cube f &&& cube (select10 P 3)) + x.z4 * (cube f &&& cube (select10 P 4)) + x.z5 * (cube f &&& cube (select10 P 5)) + x.z6 * (cube f &&& cube (select10 P 6)) + x.z7 * (cube f &&& cube (select10 P 7)) + x.z8 * (cube f &&& cube (select10 P 8)) = _
  simp only [tile10 f P _ _ h,cube_add]
  apply cube_congr; intro i j k r s t
  generalize e : P i j k = y
  have b := e ▸ u i j k r s t
  interval_cases y <;> simp [zWord]

theorem nineI {f : Box10} (x : Node10.Side) (h : BoxFit f) :
    Node10.nine (cube f) Node10.mi0 Node10.mi1 Node10.mi2 Node10.mi3 Node10.mi4 Node10.mi5 Node10.mi6 Node10.mi7 Node10.mi8 x =
      cube (fun i j k => zWord x i * f i j k) := by
  have A (n : ℕ) (u : n<9) := maskI n u
  rw [mi0_eq,A 0 (by decide),
    mi1_eq,A 1 (by decide),
    mi2_eq,A 2 (by decide),
    mi3_eq,A 3 (by decide),
    mi4_eq,A 4 (by decide),
    mi5_eq,A 5 (by decide),
    mi6_eq,A 6 (by decide),
    mi7_eq,A 7 (by decide),
    mi8_eq,A 8 (by decide)]
  exact combine9_ok (P:=axI) x h (fun i j k hi hj hk => hi)

theorem nineJ {f : Box10} (x : Node10.Side) (h : BoxFit f) :
    Node10.nine (cube f) Node10.mj0 Node10.mj1 Node10.mj2 Node10.mj3 Node10.mj4 Node10.mj5 Node10.mj6 Node10.mj7 Node10.mj8 x =
      cube (fun i j k => zWord x j * f i j k) := by
  have A (n : ℕ) (u : n<9) := maskJ n u
  rw [mj0_eq,A 0 (by decide),
    mj1_eq,A 1 (by decide),
    mj2_eq,A 2 (by decide),
    mj3_eq,A 3 (by decide),
    mj4_eq,A 4 (by decide),
    mj5_eq,A 5 (by decide),
    mj6_eq,A 6 (by decide),
    mj7_eq,A 7 (by decide),
    mj8_eq,A 8 (by decide)]
  exact combine9_ok (P:=axJ) x h (fun i j k hi hj hk => hj)

theorem nineK {f : Box10} (x : Node10.Side) (h : BoxFit f) :
    Node10.nine (cube f) Node10.mk0 Node10.mk1 Node10.mk2 Node10.mk3 Node10.mk4 Node10.mk5 Node10.mk6 Node10.mk7 Node10.mk8 x =
      cube (fun i j k => zWord x k * f i j k) := by
  have A (n : ℕ) (u : n<9) := maskK n u
  rw [mk0_eq,A 0 (by decide),
    mk1_eq,A 1 (by decide),
    mk2_eq,A 2 (by decide),
    mk3_eq,A 3 (by decide),
    mk4_eq,A 4 (by decide),
    mk5_eq,A 5 (by decide),
    mk6_eq,A 6 (by decide),
    mk7_eq,A 7 (by decide),
    mk8_eq,A 8 (by decide)]
  exact combine9_ok (P:=axK) x h (fun i j k hi hj hk => hk)

end
end T31.Node
