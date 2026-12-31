module
public import T31.Scatter16

@[expose] public section
namespace T31.Trial.Tape
open Speed Lanes
noncomputable section

def compare (n T g m R I : ℕ) :=
  let e := Scatter.packed n T 12 I R m
  !e.testBit 0 && Nat.beq (Nat.xor (F.high n) g) e

theorem compare_sound {n T g m R I : ℕ} (h : compare n T g m R I = true) :
    routeOK n T g m R I = true := by
  simp only [compare,Bool.and_eq_true,Bool.not_eq_true'] at h
  exact (by rw [routeOK,← Scatter.packed_eq n T 12 I R m h.1];exact h.2)

variable (d : Tape)
def remit (i b : ℕ) :=
  let t := d.atId i
  let k := t.to b
  let y := verdict d.f d.W t.a b t.n t.T
  if Nat.beq k 0 then Nat.beq y (F.high t.n) else
    let a := d.atId (k-1)
    Nat.ble k i && Nat.beq a.coord t.coord && proper t.a a.a b &&
      compare t.n t.T y a.n a.T a.I

def bills (i : ℕ) := (d.atId i).onBoxes (d.remit i)

theorem remit_sound {i b : ℕ} (h : d.remit i b = true) :
    d.send i b = true := by
  simp only [remit,send] at h ⊢
  split
  · rename_i e; rw [if_pos e] at h; exact h
  · rename_i e; rw [if_neg e] at h
    rw [Bool.and_eq_true] at h ⊢
    exact ⟨h.1,compare_sound h.2⟩

theorem bills_ok {a n : ℕ} (h : All d.bills a n) : All d.costs a n := by
  apply ofAll
  intro i hi
  have b := h.get (a+i) (by omega) (by omega)
  simp only [bills,costs,Unit.onBoxes] at b ⊢
  split at b
  · rename_i e; rw [if_pos e];exact b
  · rename_i e; rw [if_neg e]
    split at b
    · rename_i k;rw [if_pos k]
      exact ofAll fun j hj => d.remit_sound (all_true b j hj)
    · rename_i k;rw [if_neg k];exact d.remit_sound b
end
end T31.Trial.Tape
