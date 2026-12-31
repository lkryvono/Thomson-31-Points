module
public import T31.ColumnGrid

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

def fitH (n k x : ℕ) := Nat.beq (bits (ones4 n) k &&& x) x
def maxH (n x : ℕ) :=
  fitH n 40 x &&
    Nat.beq ((ones4 n <<< 40) &&& (ones4 n * (2*unit) + (ones4 n <<< 40) - x)) (ones4 n <<< 40)
def sizes (g : QBGrid) :=
  Nat.beq g.g.o (ones4 g.g.n) && fitH g.g.n 104 g.g.keys &&
  fitH g.g.n 40 g.g.h0 && fitH g.g.n 40 g.g.h1 && fitH g.g.n 40 g.g.h2 &&
  maxH g.g.n g.l && maxH g.g.n g.h &&
  every (fun i => fitH g.g.n 16 (coordAt g i) &&
    maxH g.g.n (plusAt g i) && maxH g.g.n (minusAt g i) &&
    maxH g.g.n (lowA g i) && maxH g.g.n (highA g i) &&
    maxH g.g.n (lowB g i) && maxH g.g.n (highB g i)) 3

theorem fitH_test {n k x : ℕ} (a : k<168) (h : fitH n k x = true) :
    Sized n k x := sized_test a (Nat.eq_of_beq_eq_true h)

theorem maxH_test {n x : ℕ} (h : maxH n x = true) : Numerals n x := by
  obtain ⟨t,s⟩ := Bool.and_eq_true_iff.mp h
  have a := fitH_test (by decide : 40<168) t
  have ok := Nat.eq_of_beq_eq_true s
  rw [one4,Nat.shiftLeft_eq,rep_mul (by decide : 0<168),rep_mul (by decide : 0<168),
    ← pack_get a.1] at ok
  have fit : Fits 40 n (fun _ => 2*unit) := fun _ _ => by dsimp only;decide
  exact ⟨a.1,fun i hi => packed_valid (by decide : 40<168) _ _ fit a.2 ok hi⟩

theorem geo_columns {g : QBGrid} (h : sizes g = true) : GeoColumns g := by
  simp only [sizes,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,u⟩,v⟩ := h
  have z (i) (hi : i<3) := forall_ok v i hi
  simp only [Bool.and_eq_true] at z
  exact ⟨a.trans (one4 _),fun i hi => fitH_test (by decide) (z i hi).1.1.1.1.1.1,
    fitH_test (by decide) b, fitH_test (by decide) c, fitH_test (by decide) d, fitH_test (by decide) e,
    fun i hi => maxH_test (z i hi).1.1.1.1.1.2, fun i hi => maxH_test (z i hi).1.1.1.1.2,
    fun i hi => maxH_test (z i hi).1.1.1.2, fun i hi => maxH_test (z i hi).1.1.2,
    fun i hi => maxH_test (z i hi).1.2,fun i hi => maxH_test (z i hi).2,maxH_test f,maxH_test u⟩

end
end T31.One.Lane
