module
public import T31.NodeScalar10
public import T31.Certificates.Node.Node10
public import T31.Bit4
@[expose] public section
namespace T31.Node
open T31.One Lane Finset
set_option exponentiation.threshold 600
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {α : Type} [Fintype α] {w n : ℕ}

def train (w : ℕ) (f p : α → ℕ) := ∑ a, (2^w)^(p a)*f a
def coef (f p : α → ℕ) (i : ℕ) := ∑ a, if p a=i then f a else 0
theorem train_rep {f p : α → ℕ} (hi : ∀ a, p a < n) :
    train w f p = pack w n (coef f p) := by
  simp only [train,pack,coef,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [mul_ite,hi i]

theorem coef_at {p : α → ℕ} (f : α → ℕ) {a : α} {i : ℕ} (h : p a = i)
    (u : ∀ b, p b = i → b=a) : coef f p i = f a := by
  unfold coef
  rw [sum_eq_single a]
  · simp [h]
  · intro j _ hj
    exact if_neg (fun e => hj (u j e))
  simp

theorem train_inj {f p : α → ℕ} (hi : ∀ a, p a < n) (inj : Function.Injective p)
    (small : ∀ a, f a < 2^w) (a : α) : get w (train w f p) (p a) = f a := by
  have fit : Fits w n (coef f p) := by
    intro i _
    by_cases q : ∃ a, p a=i
    · obtain ⟨b,rfl⟩ := q
      rw [coef_at f (a:=b) rfl (fun _ z => inj z)]
      exact small _
    push Not at q
    simp [coef,q]
  rw [train_rep hi,get_pack fit _ (hi _)]
  exact coef_at f rfl (fun _ z => inj z)

theorem train_mul {β : Type} [Fintype β] (f p : α → ℕ) (g q : β → ℕ) :
    train w f p * train w g q =
    train w (fun z : α × β => f z.1 * g z.2) (fun z => p z.1 + q z.2) := by
  rw [train,train,train,Fintype.sum_prod_type,Finset.sum_mul]
  apply sum_congr rfl; intro i _; rw [Finset.mul_sum]; apply sum_congr rfl; intro j _
  rw [pow_add];ring

theorem train_stride (w s n : ℕ) (f : ℕ → ℕ) :
    pack (w*s) n f = train w (fun i : Fin n => f i) (fun i => s*i.val) := by
  simp only [pack,train,← Fin.sum_univ_eq_sum_range,pow_mul]

def Base10 (s x : ℕ) (f : ℕ → ℕ) := x = pack (64*s) 9 f ∧ Fits 64 9 f

theorem gather10 {x : ℕ} {f : ℕ → ℕ} (H : Base10 9 x f) :
    Base10 1 (Node10.gather x) f := by
  have k : Node10.gk = rep (64*8) 9 := by decide +kernel
  have M : Node10.gm = 2^(64*9)-1 := by decide +kernel
  change ((x * Node10.gk) >>> (64*64)) &&& Node10.gm = pack 64 9 f ∧ Fits 64 9 f
  rw [M,Nat.and_two_pow_sub_one_eq_mod]
  have bounded : Tight 64 9 (((x*Node10.gk) >>> (64*64)) % 2^(64*9)) := by
    unfold Tight
    rw [← pow_mul];exact Nat.mod_lt _ (by positivity)
  refine ⟨(pack_get bounded).symm.trans (pack_eq ?_),H.2⟩
  intro i hi
  have E : get 64 (((x*Node10.gk) >>> (64*64)) % 2^(64*9)) i =
      get 64 (x*Node10.gk) (i+64) := by
    rw [← Nat.and_two_pow_sub_one_eq_mod,get_and,get_sr]
    have c : get 64 (2^(64*9)-1) i = 2^64-1 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [get_bit,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
      by_cases h : j < 64
      · simp [h,show 64*i+j<64*9 by omega]
      simp [h]
    rw [c,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (get_lt ..)]
  rw [E,H.1,k,rep_eq (by decide),train_stride,train_stride,train_mul]
  let a : Fin 9 × Fin 9 := (⟨i,hi⟩,⟨8-i,by omega⟩)
  let p := fun z : Fin 9 × Fin 9 => 9*z.1.val + 8*z.2.val
  have inj : Function.Injective p := by
    rintro ⟨i,j⟩ ⟨u,v⟩ e
    simp only [p] at e
    suffices i.val=u.val ∧ j.val=v.val from Prod.ext (Fin.ext this.1) (Fin.ext this.2)
    omega
  have c := train_inj (w:=64) (n:=137) (f:=fun z : Fin 9 × Fin 9 => f z.1 * 1)
    (p:=p) (by intro z;dsimp [p];omega) inj (by intro z;rw [mul_one];exact H.2 _ z.1.2) a
  rw [show p a = i+64 by dsimp [p,a];omega,mul_one] at c
  exact c

end
end T31.Node
