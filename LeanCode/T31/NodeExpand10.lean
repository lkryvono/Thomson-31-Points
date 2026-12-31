module
public import T31.NodePlaced10
public import T31.Walk10
@[expose] public section
namespace T31.Node
open T31.One Lane Finset Cert
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

variable {s i x : ℕ} {f : ℕ → ℕ}

def address10 (s : ℕ) (u : Fin 9 × Fin 9) := u.1.val + (s-1)*u.2.val

theorem few10 (h : s=9 ∨ s=81) (i : ℕ) :
    #{u : Fin 9 × Fin 9 | address10 s u = i} ≤ 2 := by
  let g := fun u : Fin 9 × Fin 9 => u.1.val / 8
  suffices #{u : Fin 9 × Fin 9 | address10 s u = i} ≤ #(range 2) by simpa
  apply card_le_card_of_injOn g
  · intro j _
    apply mem_range.mpr
    dsimp [g]
    omega
  intro u hu v hv e
  have a := (mem_filter.mp hu).2
  have b := (mem_filter.mp hv).2
  dsimp only [g] at e
  rcases h with rfl|rfl <;> unfold address10 at a b <;>
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem slot10 (h : s=9 ∨ s=81) (a : Fits 63 9 f) :
    Fits 64 729 (coef (fun u : Fin 9 × Fin 9 => f u.1*1) (address10 s)) := by
  intro i _
  unfold coef
  rw [← sum_filter]
  apply lt_of_le_of_lt (b := ∑ _u ∈ univ.filter (fun u : Fin 9 × Fin 9 => address10 s u = i), ((2:ℕ)^63-1))
  · apply sum_le_sum
    intro u _
    have := a _ u.1.2
    rw [mul_one]
    omega
  rw [sum_const,smul_eq_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (few10 h i)) (by decide)

theorem expand10 (h : s=9 ∨ s=81) (H : Base10 1 x f) (a : Fits 63 9 f) (u : i<9) :
    get 64 (x * rep (64*(s-1)) 9) (s*i) = f i := by
  have b : 0 < 64*(s-1) := by omega
  have X : x = train 64 (fun j : Fin 9 => f j.val) (fun j => j.val) := by
    rw [H.1]
    simp only [pack,train,← Fin.sum_univ_eq_sum_range]
  rw [X,rep_eq b,train_stride,train_mul]
  let g := fun z : Fin 9 × Fin 9 => f z.1 * 1
  change get 64 (train 64 g (address10 s)) (s*i) = _
  have ok : ∀ j, address10 s j < 729 := by
    intro j
    rcases h with rfl|rfl <;> unfold address10 <;> omega
  have lt : s*i<729 := by rcases h with rfl|rfl <;> omega
  rw [train_rep ok,get_pack (slot10 h a) _ lt]
  let z : Fin 9 × Fin 9 := (⟨i,u⟩,⟨i,u⟩)
  have fz : g z=f i := by simp [g,z]
  refine Eq.trans (coef_at g (p:=address10 s) (a:=z) ?_ ?_) fz
  · rcases h with rfl|rfl <;> dsimp [z,address10] <;> omega
  intro j eq
  rcases h with rfl|rfl <;> unfold address10 at eq <;>
    exact Prod.ext (Fin.ext (show j.1.val=i by omega)) (Fin.ext (show j.2.val=i by omega))

theorem place10 {K M : ℕ} (h : s=9 ∨ s=81)
    (k : K = rep (64*(s-1)) 9) (m : M = rep (64*s) 9 * (2^64-1))
    (H : Base10 1 x f) (a : Fits 63 9 f) :
    Base10 s ((x*K) &&& M) f := by
  have p : 0 < s := by omega
  rw [rep_mul (by omega)] at m
  have ff : Fits (64*s) 9 (fun _ => 2^64-1) := by
    intro _ _
    exact lt_of_lt_of_le (by decide : (2:ℕ)^64-1<2^64) (Nat.pow_le_pow_right (by decide) (by omega))
  have small : Tight (64*s) 9 M := m.symm ▸ tight_pack ff
  have b : Tight (64*s) 9 ((x*K) &&& M) := lt_of_le_of_lt Nat.and_le_right small
  refine ⟨(pack_get b).symm.trans (pack_eq ?_),H.2⟩
  intro i hi
  rw [get_and,m,get_pack ff i hi,low10 p,k,expand10 h H a hi]

theorem s9_ok (H : Base10 1 x f) (a : Fits 63 9 f) :
    Base10 9 (Node10.s9 x) f :=
  place10 (K:=Node10.k19) (M:=Node10.m19) (Or.inl rfl) (by decide +kernel) (by decide +kernel) H a
theorem s81_ok (H : Base10 1 x f) (a : Fits 63 9 f) :
    Base10 81 (Node10.s81 x) f :=
  place10 (K:=Node10.k181) (M:=Node10.m181) (Or.inr rfl) (by decide +kernel) (by decide +kernel) H a
end
end T31.Node
