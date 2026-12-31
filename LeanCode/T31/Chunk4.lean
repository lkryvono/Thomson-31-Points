module
public import T31.Block4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

abbrev Row := ℕ → ℕ
abbrev Slice (f : Row) (i : ℕ) : Row := fun k => get 128 (f k) i
structure Bound (n x t : ℕ) (f : Row) : Prop where
  word : x = pack 128 n f
  cap : ∀ i, i<n → f i ≤ t

variable {n x y a b : ℕ} {f g : Row}

theorem Bound.widen (u : Bound n x a f) (h : a ≤ b) : Bound n x b f :=
  ⟨u.word,fun j hj => le_trans (u.cap j hj) h⟩
theorem Bound.fit (u : Bound n x a f) {k : ℕ} (h : a < 2^k) : Fits k n f :=
  fun i hi => lt_of_le_of_lt (u.cap i hi) h
theorem Bound.read (u : Bound n x a f) (h : a < 2^128) {i : ℕ} (j : i<n) :
    get 128 x i = f i := by rw [u.word,get_pack (u.fit h) i j]
theorem Bound.add (u : Bound n x a f) (v : Bound n y b g) :
    Bound n (x+y) (a+b) (fun i => f i+g i) :=
  ⟨by rw [u.word,v.word,pack_add],fun i hi => Nat.add_le_add (u.cap i hi) (v.cap i hi)⟩
theorem Bound.mul (u : Bound n x a f) (c : ℕ) :
    Bound n (x*c) (a*c) (fun i => f i*c) :=
  ⟨by rw [u.word,pack_mul],fun i hi => Nat.mul_le_mul_right _ (u.cap i hi)⟩
theorem Bound.left (u : Bound n x a f) (c : ℕ) :
    Bound n (c*x) (c*a) (fun i => c*f i) :=
  ⟨by rw [mul_comm,u.word,pack_mul]; exact pack_eq fun _ _ => mul_comm ..,
   fun i hi => Nat.mul_le_mul_left _ (u.cap i hi)⟩

theorem Bound.sub (u : Bound n x a f) (v : Bound n y b g) (p : ∀ i, i<n → g i ≤ f i) :
    Bound n (x-y) a (fun i => f i-g i) :=
  ⟨by rw [u.word,v.word,pack_sub p],fun i hi => le_trans (Nat.sub_le ..) (u.cap i hi)⟩
theorem Bound.max (u : Bound n x a f) (v : Bound n y a g) (p : a<2^127) :
    Bound n (maxPacked (rep 128 n) x y) a (fun i => Max.max (f i) (g i)) :=
  ⟨by rw [u.word,v.word,max128 (u.fit p) (v.fit p)];rfl,
   fun i hi => max_le (u.cap i hi) (v.cap i hi)⟩
theorem Bound.ceiling (u : Bound n x a f) (p : ∀ i, i<n → f i ≤ b) : Bound n x b f :=
  ⟨u.word,p⟩
theorem repeated (n c : ℕ) : Bound n (rep 128 n*c) c (fun _ => c) :=
  ⟨rep_mul (by decide) _ _,fun _ _ => le_rfl⟩
theorem repeat_left (n c : ℕ) : Bound n (c*rep 128 n) c (fun _ => c) := by
  rw [mul_comm]
  exact repeated n c

theorem bulk_eq : bulk = 2^120 := by decide
theorem bulk_ctr : bulk = ctr*ctr := by decide

theorem Bound.unbias (u : Bound n x (a*2^61) f) (s : a ≤ ctr) :
    Bound n (unbiased (rep 128 n) a x) (2*bulk) (fun i => unbiased 1 a (f i)) := by
  have v := u.add (repeat_left n (bulk-a*ctr))
  have ok : a*2^61+(bulk-a*ctr) ≤ 2*bulk := by rw [bulk_eq]; unfold ctr at *;omega
  have w := v.widen ok
  unfold unbiased
  simp only [show ∀ z, Nat.mul z 1 = z from fun z => Nat.mul_one z]
  exact w

theorem bound_diff {u v : ℕ} (a : u<2^56) (b : v<2^56) : diff u v < 2^56 := by
  change u-v+(v-u) < 2^56
  omega
structure Columns (n : ℕ) (f : Row) : Prop where
  key : Bound n (f 0) (2^24-1) (fun i => Slice f i 0)
  field : ∀ k, k < 401 → Bound n (f k) (2^61) (fun i => Slice f i k)

theorem Columns.prod (u : Columns n f) {k : ℕ} (s : k<400) (x b : ℕ) :
    Bound n (pmul f k x b) (diff x b*2^61) (fun i => pmul (Slice f i) k x b) := by
  by_cases z : b≤x
  · have eq : diff x b = x-b := by change x-b+(b-x) = x-b;omega
    simp only [eq,pmul,Nat.ble_eq_true_of_le z,Bool.cond_true,mul_comm (x-b)]
    exact (u.field k (by omega)).mul _
  have eq : diff x b = b-x := by change x-b+(b-x) = b-x;omega
  have l : Nat.ble b x = false := Bool.eq_false_iff.mpr (fun h => z (Nat.le_of_ble_eq_true h))
  simp only [eq,pmul,l,Bool.cond_false,mul_comm (b-x)]
  exact (u.field (k+1) (by omega)).mul _

end
end T31.One.Lane.Block
