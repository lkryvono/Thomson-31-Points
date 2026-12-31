module
public import T31.Lanes16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open CAP
noncomputable section

theorem xor_zero {x y : ℕ} : x ^^^ y = 0 ↔ x=y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    have e := congrArg (fun n : ℕ => n.testBit k) h
    simp only [Nat.testBit_xor,Nat.zero_testBit] at e
    cases a : x.testBit k <;> cases b : y.testBit k <;> simp_all
  · rintro rfl; simp

theorem cut_eq (x y : ℕ) (hx : x < 256) (hy : y < 256) :
    cut (256-(x ^^^ y)) 8 1 = if x=y then 1 else 0 := by
  have a : x ^^^ y < 256 := Nat.xor_lt_two_pow (n:=8) hx hy
  rw [cut,Nat.shiftRight_eq_div_pow]
  split
  · rename_i h; rw [xor_zero.mpr h]; decide
  · rename_i h
    have e := mt xor_zero.mp h
    norm_num
    omega

theorem times_ones (n c : ℕ) :
    Speed.F.ones n * c = packSum 96 n (fun _ => c) := by
  change ones 96 n * c = _
  rw [ones_eq _ _ (by decide),mul_comm,packSum_const 96 n c]
theorem ones96 (n : ℕ) : Speed.F.ones n = packSum 96 n (fun _ => 1) :=
  ones_eq _ _ (by decide)

theorem eq_mask {n k : ℕ} (f : ℕ → ℕ) (hf : ∀ i<n, f i < 256) (hk : k < 256) :
    Speed.F.eqMask n (packSum 96 n f) k =
      packSum 96 n (fun i => if f i = k then 1 else 0) := by
  let c := Speed.F.ones n
  change c &&& (((c <<< 8) - (packSum 96 n f ^^^ (k*c))) >>> 8) = _
  have hx : ∀ i<n, f i < 2^96 := fun i h => (hf i h).trans (by decide)
  have hy : k < 2^96 := hk.trans (by decide)
  have col1 : ∀ x, (x >>> 8) &&& c = packSum 96 n (fun i => cut (slot 96 x i) 8 1) :=
    fun x => by dsimp only [c]; rw [ones96]; exact column (d:=96) (n:=n) (w:=1) (b:=8) x (by decide)
  rw [Nat.and_comm,col1,Nat.shiftLeft_eq,mul_comm k c]
  dsimp only [c]
  rw [times_ones,times_ones,packXor _ _ hx (fun _ _ => hy)]
  have l : ∀ i<n, f i ^^^ k < 256 := fun i hi => Nat.xor_lt_two_pow (n:=8) (hf i hi) hk
  rw [packSum_sub _ _ _ _ (fun i h => (l i h).le)]
  apply packSum_congr
  intro i h
  rw [slot_packSum _ _ _ (fun _ _ => (Nat.sub_le ..).trans_lt (by decide)) _ h]
  exact cut_eq _ _ (hf i h) hk

end
end T31.Lanes
