module
public import T31.ParallelPay

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

def width128 (m x : ℕ) := Nat.beq (Nat.land x m) x
def fitsG (o : ℕ) (f : Row) :=
  width128 (o*(2^24-1)) (f 0) && bindN (o*(2^61-1)) (fun m => every (fun k => width128 m (f k)) 401)
def checkWidth (n : ℕ) (g : SGrid) :=
  Nat.beq g.o (rep 128 n) && fitsG g.o g.a && fitsG g.o g.b && fitsG g.o g.c

theorem width_result {n x k : ℕ} (a : k<128) (ok : width128 (rep 128 n*(2^k-1)) x = true) :
    Bound n x (2^k-1) (get 128 x) := by
  obtain ⟨t,s⟩ := maskFits a (Nat.eq_of_beq_eq_true ok)
  exact ⟨(pack_get t).symm,fun i hi => Nat.le_sub_one_of_lt (s i hi)⟩

theorem fitsG_ok {n : ℕ} {f : Row} (t : fitsG (rep 128 n) f = true) : Columns n f := by
  obtain ⟨k,s⟩ := Bool.and_eq_true_iff.mp t
  rw [show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x))] at s
  exact ⟨width_result (by decide : 24<128) k,fun i hi =>
    (width_result (by decide : 61<128) (forall_ok s i hi)).widen (Nat.sub_le ..)⟩

theorem enough {cp : CP} {g : SGrid} (ok : checkWidth cp.nl g = true) : Enough cp g := by
  simp only [checkWidth,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨⟨eq,a⟩,b⟩,c⟩ := ok
  rw [eq] at a b c
  exact ⟨eq,fitsG_ok a,fitsG_ok b,fitsG_ok c⟩

end
end T31.One.Lane.Block
