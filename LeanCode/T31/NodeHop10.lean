module
public import T31.NodeRule10
@[expose] public section
namespace T31.Node.Record
open T31.One Lane Lane.Form Cert Node10 T31.Face Est Lane.Fix Finset
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 620

variable {r n : ℕ}

def hopFast (r n : ℕ) :=
  let v := s9 (Node10.fld r n)
  let d := step r n
  let w := Nat.shiftRight v 576
  Nat.ble d 536870912 && geW (Nat.add v (Nat.mul d o9)) w h8w &&
    geW (Nat.add w (Nat.mul d o9)) v h8w

def fastLimits (r : ℕ) := basic r &&
    minOK r 2 536870912 && minOK r 3 536870912 && minOK r 4 268435456 &&
    minOK r 5 268435456 && hopFast r 4 && hopFast r 5

private theorem every_ok {u : ℕ → Bool} {n : ℕ} (h : ∀ i, i<n → u i = true) :
    every u n = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact Bool.and_eq_true_iff.mpr ⟨h n (by omega),ih (fun i hi => h i (by omega))⟩

theorem hop_fast (a : large r n 29 = true) (h : hopFast r n = true) : hopOK r n = true := by
  let f := val r n
  let g := fun j => if j<8 then f (j+1) else 0
  have F : Fits 29 9 f := small a (by decide)
  have L := s9_ok (fld10 r n) (fits_to F (by decide))
  have G : Fits 29 9 g := by
    intro i hi
    dsimp [g]
    split
    · exact F _ (by omega)
    decide
  have nxt : (pack 576 9 f >>> 576) = pack 576 9 g := by
    rw [packS _ 8,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by positivity)]
    rw [Nat.div_eq_of_lt (fits_to F (by decide : 29 ≤ 576) 0 (by decide)),zero_add]
    conv_rhs => unfold pack; rw [sum_range_succ]; simp only [g,show ¬ 8<8 by decide,if_false,mul_zero,add_zero]
    exact pack_eq fun i hi => (if_pos hi).symm
  let d := step r n
  change (Nat.ble d 536870912 &&
    geW (s9 (Node10.fld r n)+d*o9) (s9 (Node10.fld r n) >>> 576) h8w &&
    geW ((s9 (Node10.fld r n) >>> 576)+d*o9) (s9 (Node10.fld r n)) h8w) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨b,up⟩,dn⟩ := h
  have B : d ≤ 536870912 := Nat.ble_eq.mp b
  have plus {t : ℕ → ℕ} (a : Fits 29 9 t) : Fits 575 9 (fun i => t i+d) := by
    intro i hi
    have := a i hi
    change t i+d<2^575
    omega
  change s9 (Node10.fld r n) = pack 576 9 f ∧ _ at L
  rw [L.1,nxt,o9rep,Nat.mul_comm d,rep_mul (by decide),pack_add] at up dn
  refine Bool.and_eq_true_iff.mpr ⟨b,?_⟩
  apply every_ok
  intro i hi
  have v := ge10 (plus F) (fits_to G (by decide)) up (h8pos ⟨i,hi⟩) (by omega)
  have u := ge10 (plus G) (fits_to F (by decide)) dn (h8pos ⟨i,hi⟩) (by omega)
  simp only [g,if_pos hi] at v u
  simp only [Bool.and_eq_true,Nat.ble_eq,wrd10]
  exact ⟨v,u⟩

theorem fast_ok (h : fastLimits r = true) : limitOK r = true := by
  simp only [fastLimits,Bool.and_eq_true] at h
  obtain ⟨⟨b,u⟩,v⟩ := h
  have x := b.1.1.1.1
  simp only [basic,Bool.and_eq_true] at x
  simp only [limitOK,Bool.and_eq_true]
  exact ⟨⟨b,hop_fast x.1.1.1.2 u⟩,hop_fast x.1.1.2 v⟩
end
end T31.Node.Record
