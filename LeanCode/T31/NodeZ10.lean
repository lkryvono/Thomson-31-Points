module
public import T31.NodeShape10
@[expose] public section
namespace T31.Node
open T31.One Lane Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 600

def zWord (x : Node10.Side) : ℕ → ℕ
 | 0 => x.z0
 | 1 => x.z1
 | 2 => x.z2
 | 3 => x.z3
 | 4 => x.z4
 | 5 => x.z5
 | 6 => x.z6
 | 7 => x.z7
 | 8 => x.z8
 | _ => 0
def checkZ10 (x : Node10.Side) : Bool :=
  Nat.blt (x.z0 ||| x.z1 ||| x.z2 ||| x.z3 ||| x.z4 ||| x.z5 ||| x.z6 ||| x.z7 ||| x.z8 ||| x.zx) 4294967296

noncomputable section
variable {x : Node10.Side} {Z : ℕ} {f : ℕ → ℕ}
theorem smallZ10 (e : checkZ10 x = true) : Fits 32 9 (zWord x) ∧ x.zx < 2^32 := by
  have b := Nat.blt_eq.mp e
  refine ⟨?_,lt_of_le_of_lt Nat.right_le_or b⟩
  intro i hi
  apply lt_of_le_of_lt _ b
  interval_cases i <;> simp only [zWord]
  all_goals
    repeat' first | exact Nat.right_le_or | exact le_rfl | apply le_trans _ Nat.left_le_or

theorem zs10 (x : Node10.Side) : Node10.zs x = pack 576 9 (zWord x) := by
  rw [packS _ 8,packS _ 7,packS _ 6,packS _ 5,packS _ 4,packS _ 3,packS _ 2,packS _ 1,packS _ 0]
  have z (f : ℕ → ℕ) : pack 576 0 f = 0 := by simp [pack]
  rw [z,mul_zero,add_zero]
  change ((((((((((((((((x.z8 <<< 576) + x.z7) <<< 576) + x.z6) <<< 576) + x.z5) <<< 576) + x.z4) <<< 576) + x.z3) <<< 576) + x.z2) <<< 576) + x.z1) <<< 576) + x.z0) = _
  have pl (a b : ℕ) : (a <<< 576) + b = b + 2^576*a := by
    rw [Nat.shiftLeft_eq,Nat.mul_comm,add_comm]
  simp only [pl]
  rfl

theorem zs_next (h : Fits 32 9 (zWord x)) :
    (Node10.zs x >>> 576) = pack 576 9 (fun j => zWord x (j+1)) := by
  rw [zs10,packS _ 8,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by positivity)]
  have l := fits_to h (by decide : 32 ≤ 576) 0 (by decide)
  rw [Nat.div_eq_of_lt l,zero_add]
  conv_rhs => unfold pack; rw [sum_range_succ];simp only [zWord,show (8:ℕ)+1=9 by rfl,mul_zero,add_zero]
  rfl

theorem h8pos : ∀ i : Fin 8, Node10.h8w.testBit (576*i.val+575) = true := by decide +kernel
theorem o9rep : Node10.o9 = rep 576 9 := by decide +kernel
theorem o1rep : Node10.o1 = rep 64 9 := by decide +kernel

structure ZData (x : Node10.Side) (f : ℕ → ℕ) : Prop where
  uu : x.uu ≤ 536870912
  uv : x.uv ≤ 536870912
  uz : x.uz ≤ 268435456
  words : Fits 32 9 (zWord x)
  step : x.zx < 2^32
  val : ∀ i, i<9 → zWord x i + (268435456-x.uz) = f i
  up : ∀ i, i<8 → zWord x (i+1) ≤ zWord x i + x.zx
  dn : ∀ i, i<8 → zWord x i ≤ zWord x (i+1) + x.zx

theorem layoutZ10 (H : Base10 9 Z f) (h : Node10.layZ Z x = true) (e : checkZ10 x = true) :
    ZData x f := by
  change (Nat.beq (Node10.zs x + (268435456-x.uz)*Node10.o9) Z &&
    Nat.ble x.uu 536870912 && Nat.ble x.uv 536870912 && Nat.ble x.uz 268435456 &&
    Node10.geW (Node10.zs x+x.zx*Node10.o9) (Node10.zs x >>> 576) Node10.h8w &&
    Node10.geW ((Node10.zs x >>> 576)+x.zx*Node10.o9) (Node10.zs x) Node10.h8w) = true at h
  simp only [Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨l,u⟩,v⟩,z⟩,up⟩,dn⟩ := h
  obtain ⟨m,n⟩ := smallZ10 e
  have L := Nat.eq_of_beq_eq_true l
  rw [zs10,o9rep,H.1] at L
  refine ⟨u,v,z,m,n,eq10 (by decide : 64≤576) m H.2 (by omega) L,?_,?_⟩
  all_goals
    have d : Fits 32 9 (fun i => zWord x (i+1)) := by
      intro i hi
      by_cases w : i+1<9
      · exact m _ w
      change zWord x (i+1) < 2^32
      rw [show i+1=9 by omega];exact (by decide : 0<2^32)
    have plus {g : ℕ → ℕ} (a : Fits 32 9 g) : Fits 575 9 (fun i => g i+x.zx) := by
      intro i hi
      have := a i hi
      change g i + x.zx < 2^575
      omega
    rw [zs_next m,zs10,o9rep,Nat.mul_comm x.zx,rep_mul (by decide),pack_add] at up dn
    intro i hi
  · exact ge10 (plus m) (fits_to d (by decide)) up (h8pos ⟨i,hi⟩) (by omega)
  exact ge10 (plus d) (fits_to m (by decide)) dn (h8pos ⟨i,hi⟩) (by omega)

end
end T31.Node
