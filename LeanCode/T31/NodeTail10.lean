module
public import T31.NodeToAxis10
@[expose] public section
namespace T31.Node.Record
open T31.One Lane Lane.Form Cert Node10 T31.Face Est Lane.Fix Finset
noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
set_option exponentiation.threshold 620

def index17 (j : Fin 17) : Fin 24 := ⟨7+j.val,by omega⟩
theorem tailFin : univ \ head7 = univ.image index17 := by decide +kernel

theorem tailSum (d : Data) (n : ℕ) (u : Fin 24 → ℕ) :
    tailWord d n u = ∑ j : Fin 17, at40 d.tail j.val * u (index17 j) := by
  have inj : Function.Injective index17 := by
    intro j k e
    have := congrArg Fin.val e
    dsimp only [index17] at this
    exact Fin.ext (by omega)
  rw [tailWord,tailFin,sum_image (fun _ _ _ _ e => inj e)]
  refine sum_congr rfl fun j _ => ?_
  have h : ¬ (index17 j).val < 7 := by dsimp [index17];omega
  rw [wt24,chargeM,if_neg h,show (index17 j).val - 7 = j.val by dsimp [index17];omega]

def packedTail (d : Data) (Y : ℕ → ℕ) := sigma (fun j => at40 d.tail j * Y j) 17

theorem tailPacked (d : Data) (n : ℕ) (Y : ℕ → ℕ) (y : ℕ → Fin 24 → ℕ)
    (a : ∀ j : Fin 17, Strided10 (Y j) (fun i => y i (index17 j)) 80) :
    Strided10 (packedTail d Y) (fun i => tailWord d n (y i)) 144 := by
  constructor
  · rw [packedTail,sigma_fin]
    simp only [tailSum,pack,Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have t : ∀ j : Fin 17, Y j = pack 576 9 (fun b => y b (index17 j)) := fun j => (a j).code
    simp only [t,pack,Finset.mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  intro i hi
  change tailWord d n (y i) < _
  rw [tailSum]
  apply lt_of_le_of_lt (b:=∑ _j : Fin 17, (2:ℕ)^40*2^80)
  · refine sum_le_sum fun j _ => ?_
    exact Nat.mul_le_mul (at_lt _ j.val 40).le ((a j).small i hi).le
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  decide

end
end T31.Node.Record
