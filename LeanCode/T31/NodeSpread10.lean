module
public import T31.NodeLanes10
@[expose] public section
namespace T31.Node
open T31.One Lane Finset Cert
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

theorem stride10 {x : ℕ} {f : ℕ → ℕ} (H : Base10 9 x f) (i : ℕ) (u : i<9) :
    get 576 (x*Node10.sk) (9*i) = f i := by
  have K : Node10.sk = rep (576*8) 9 := by decide +kernel
  have X : x = train 576 (fun j : Fin 9 => f j.val) (fun j => j.val) := by
    rw [H.1]
    simp only [pack,train,← Fin.sum_univ_eq_sum_range]
  rw [X,K,rep_eq (by decide),train_stride,train_mul]
  let a := fun z : Fin 9 × Fin 9 => f z.1 * 1
  let p := fun z : Fin 9 × Fin 9 => z.1.val + 8*z.2.val
  change atN (train 576 a p) 576 (9*i) = _
  have small : ∑ j, a j < 2^576 := by
    apply lt_of_le_of_lt (b:=∑ _ : Fin 9 × Fin 9, (2:ℕ)^64)
    · apply sum_le_sum;intro j _;simp only [a,mul_one];exact (H.2 _ j.1.2).le
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul]
    decide +kernel
  have F : train 576 a p = ∑ j, a j*(2^576)^(p j) := by
    unfold train;exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [F,pick _ _ small]
  let z : Fin 9 × Fin 9 := (⟨i,u⟩,⟨i,u⟩)
  have fz : a z=f i := by simp [a,z]
  refine Eq.trans (coef_at a (p:=p) (a:=z) ?_ ?_) fz
  · dsimp [p,z];omega
  intro b h
  dsimp [p] at h
  exact Prod.ext (Fin.ext (show b.1.val=i by omega)) (Fin.ext (show b.2.val=i by omega))

theorem low10 {x w s : ℕ} (p : 0 < s) (i : ℕ) :
    get (w*s) x i &&& (2^w-1) = get w x (s*i) := by
  have a := get_sub w x s i 0 p
  rw [Nat.add_zero,get0,← Nat.and_two_pow_sub_one_eq_mod] at a
  exact a

theorem spread10 {x : ℕ} {f : ℕ → ℕ} (H : Base10 9 x f) :
    Base10 81 (Node10.spread x) f := by
  have M : Node10.sm = (rep (64*81) 9) * (2^64-1) := by decide +kernel
  rw [rep_mul (by decide)] at M
  have ff : Fits (64*81) 9 (fun _ => 2^64-1) := by
    intro i _;dsimp;decide +kernel
  have h : Tight (64*81) 9 Node10.sm := M.symm ▸ tight_pack ff
  have b : Tight (64*81) 9 ((x*Node10.sk) &&& Node10.sm) :=
    lt_of_le_of_lt Nat.and_le_right h
  refine ⟨(pack_get b).symm.trans (pack_eq ?_),H.2⟩
  intro i hi
  rw [get_and,M,get_pack ff i hi,low10 (by decide)]
  rw [show 81*i=9*(9*i) by omega,← low10 (w:=64) (s:=9) (by decide),stride10 H i hi]
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (H.2 i hi)]

end
end T31.Node
