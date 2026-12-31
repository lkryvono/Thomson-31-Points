module
public import T31.InitialPay
public import T31.Pilot.Dictionary
@[expose] public section
noncomputable section
namespace T31.Search.Surface.Invoice
open T31.Net Packed Packed.Pilot
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

def tick (x i : Nat) (a : Tariff.Book) :=
  let v := Dictionary.pick 64 x i
  Nat.beq (field v 29 24) 0 || a.test (field v 0 29) (field v 29 24)
def strip (a : Tariff.Book) (x first n : Nat) :=
  (List.range n).all (fun i => tick x (first+i) a)
def RangeOK (a : Tariff.Book) (x first last : Nat) :=
  ∀ i, first ≤ i → i < last → a.entry (data x) i=true
variable {x i j k : Nat} {a : Tariff.Book}
theorem slice (n : Nat) (s : i+n=j) (h : strip a x i n=true) :
    RangeOK a x i j := by
  intro b lo hi
  have t := List.all_eq_true.mp h (b-i) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at t
  have key : field x (64*b) 29 = field (Dictionary.pick 64 x b) 0 29 := by
    apply fieldCongr
    intro l hl
    rw [Nat.zero_add]
    exact (Dictionary.low _ _ _ l (by omega)).symm
  have fee : field x (64*b+29) 24 = field (Dictionary.pick 64 x b) 29 24 := by
    apply fieldCongr
    intro l hl
    rw [Nat.add_assoc]
    exact (Dictionary.low _ _ _ _ (by omega)).symm
  unfold Tariff.Book.entry
  apply Bool.or_eq_true_iff.mpr
  right
  change a.test (field x _ _) (field x _ _) = true
  rw [key,fee]
  rcases Bool.or_eq_true_iff.mp t with z|ok
  · have zz := Nat.beq_eq.mp z
    rw [zz]
    have nil (f g n w p r : Nat) (accept : Nat → Bool)
        (good : ∀ i, accept i=true) : Tariff.visits f g accept n w p r=true := by
      induction n generalizing w p r with
      | zero => exact good _
      | succ n ih =>
        rw [Tariff.visits]
        exact List.all_eq_true.mpr (fun _ _ => ih _ _ _)
    apply nil
    intro w
    simp [Nat.ble_eq]
  · exact ok

theorem join (m : Nat) (l : RangeOK a x i m) (r : RangeOK a x m j) : RangeOK a x i j :=
  fun b s t => if g : b<m then l b s g else r b (by omega) t
theorem entire (h : RangeOK a x 0 j) : a.check (size j) (data x)=true :=
  List.all_eq_true.mpr (fun i z => h i (Nat.zero_le _) (List.mem_range.mp z))

/-- The order of neighbors inside the printed dense arrays is little endian.
An ordinary tariff is independent of the starting point and the orientation. -/
def base (K : Nat) : Nat → Nat → Nat
 | 0,_ => 0
 | h+1,w => Nat.add (Nat.sub (Nat.mod w 6) 1) (Nat.mul K (base K h (Nat.div w 6)))
def start4 (h : Nat) := bif Nat.ble h 4 then 0 else bif Nat.beq h 5 then 256 else
  bif Nat.beq h 6 then 1280 else 5376
def start5 (h : Nat) := bif Nat.ble h 4 then 0 else bif Nat.beq h 5 then 625 else
  bif Nat.beq h 6 then 3750 else bif Nat.beq h 7 then 19375 else 97500
def amount (K h w : Nat) (cols : Nat → Nat) :=
  let k := Nat.add (bif Nat.beq K 4 then start4 h else start5 h) (base K h w)
  Nat.land (Nat.shiftRight (cols (Nat.div k 256)) (Nat.mul (Nat.mod k 256) 64)) 18446744073709551615
end T31.Search.Surface.Invoice
end
