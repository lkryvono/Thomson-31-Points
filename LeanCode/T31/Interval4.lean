module
public import T31.Own4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

variable {f : Row} {n : ℕ}

theorem iv_safe {l h : ℕ} (a : l<2^56) (b : h<2^56) :
    U*(2^61+2^61)+(l+h)*ctr ≤ bulk ∧
    bulk+h*2^61+l*2^61+2*U*ctr ≤ 2*bulk := by
  rw [bulk_eq]
  unfold U ctr
  omega

theorem iv_pack {k l h : ℕ} (a : Columns n f) (s : k<400) (u : l<2^56) (v : h<2^56) :
    Bound n (iv4 (rep 128 n) f k l h) (2*bulk) (fun i => iv4 1 (Slice f i) k l h) := by
  have x := a.field k (by omega)
  have y := a.field (k+1) (by omega)
  have z := ((repeated n bulk).add (x.left h)).add (y.left l)
  have z := z.add (repeat_left n (2*U*ctr))
  have w := ((x.add y).left U).add (repeat_left n ((l+h)*ctr))
  obtain ⟨de,up⟩ := iv_safe u v
  have t := z.sub w (by
    intro i hi
    apply le_trans ((w.cap i hi).trans de)
    exact le_trans (Nat.le_add_right ..) (le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)))
  have o := t.widen up
  unfold iv4
  simp only [show ∀ z, Nat.mul z 1 = z from fun z => Nat.mul_one z,show ∀ z, Nat.mul 1 z = z from fun z => Nat.one_mul z]
  exact o

theorem off_pack {k l h x : ℕ} (a : Columns n f) (s : k<400)
    (u : l<2^56) (v : h<2^56) (t : x<2^56) :
    Bound n (off4 (rep 128 n) f k l h x) (4*bulk) (fun i => off4 1 (Slice f i) k l h x) :=
  ((iv_pack a s u v).add (neg_pack a t)).widen (by decide)

def scOwn (f : Row) (p l h : ℕ) :=
  own4 1 f p + max (iv4 1 f 33 l h) (iv4 1 f 35 l h)

theorem self_pack {p l h : ℕ} (a : Columns n f) (s : Small6 p) (u : l<2^56) (v : h<2^56) :
    Bound n (own4 (rep 128 n) f p + maxPacked (rep 128 n)
      (iv4 (rep 128 n) f 33 l h) (iv4 (rep 128 n) f 35 l h))
      (4*bulk) (fun i => scOwn (Slice f i) p l h) :=
  ((own_pack a s).add ((iv_pack a (by decide : 33<400) u v).max
    (iv_pack a (by decide : 35<400) u v) (by decide))).widen (by decide)

end
end T31.One.Lane.Block
