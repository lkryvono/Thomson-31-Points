module
public import T31.Guard4
public import T31.JetComplete

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section
variable {f : Row} {n : ℕ}

theorem iv_safeG {l h : ℕ} (a : l<2^56) (b : h<2^56) :
    U*(2^61+2^61)+(l+h)*ctr ≤ bulk ∧
    bulk+h*2^61+l*2^61+(2*U*ctr+(U-h)+(U-l)) ≤ 2*bulk := by
  rw [bulk_eq]
  unfold U ctr
  omega

theorem iv_packG {k l h : ℕ} (a : Columns n f) (s : k<400) (u : l<2^56) (v : h<2^56) :
    Bound n (ivG (rep 128 n) f k l h) (2*bulk) (fun i => ivG 1 (Slice f i) k l h) := by
  have x := a.field k (by omega)
  have y := a.field (k+1) (by omega)
  have z := ((repeated n bulk).add (x.left h)).add (y.left l)
  have z := z.add (repeat_left n (2*U*ctr+(U-h)+(U-l)))
  have w := ((x.add y).left U).add (repeat_left n ((l+h)*ctr))
  obtain ⟨de,up⟩ := iv_safeG u v
  have t := z.sub w (by
    intro i hi
    apply le_trans ((w.cap i hi).trans de)
    exact le_trans (Nat.le_add_right ..) (le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)))
  have o := t.widen up
  unfold ivG
  simp only [show ∀ z, Nat.mul z 1 = z from fun z => Nat.mul_one z,show ∀ z, Nat.mul 1 z = z from fun z => Nat.one_mul z]
  exact o

theorem off_packG {k l h x : ℕ} (a : Columns n f) (s : k<400)
    (u : l<2^56) (v : h<2^56) (t : x<2^56) :
    Bound n (offG (rep 128 n) f k l h x) (4*bulk) (fun i => offG 1 (Slice f i) k l h x) :=
  ((iv_packG a s u v).add (neg_pack a t)).widen (by decide)

def scOwnG (f : Row) (p l h : ℕ) :=
  own4 1 f p + max (ivG 1 f 33 l h) (ivG 1 f 35 l h)

theorem self_packG {p l h : ℕ} (a : Columns n f) (s : Small6 p) (u : l<2^56) (v : h<2^56) :
    Bound n (own4 (rep 128 n) f p + maxPacked (rep 128 n)
      (ivG (rep 128 n) f 33 l h) (ivG (rep 128 n) f 35 l h))
      (4*bulk) (fun i => scOwnG (Slice f i) p l h) :=
  ((own_pack a s).add ((iv_packG a (by decide : 33<400) u v).max
    (iv_packG a (by decide : 35<400) u v) (by decide))).widen (by decide)
def makeWG (o : ℕ) (f g h : Row) (q p : ℕ) : Slots :=
  let l := at56 p 0
  let r := at56 p 1
  let lo := at56 p 6
  let hi := at56 p 7
  ⟨0, own4 o f q + maxPacked o (ivG o f 33 (at56 p 2) (at56 p 3)) (ivG o f 35 (at56 p 2) (at56 p 3)),
    ivG o g 5 lo hi, ivG o g 9 lo hi, ivG o h 7 lo hi, ivG o h 11 lo hi,
    ivG o f 37 l r, ivG o f 39 l r,
    offG o g 37 l r (at56 p 5), offG o g 39 l r (at56 p 5),
    offG o h 37 l r (at56 p 4), offG o h 39 l r (at56 p 4)⟩

def singleWG (f g h : Row) (q p : ℕ) : Slots :=
  let l := at56 p 0
  let r := at56 p 1
  let lo := at56 p 6
  let hi := at56 p 7
  ⟨0, own4 1 f q + max (ivG 1 f 33 (at56 p 2) (at56 p 3)) (ivG 1 f 35 (at56 p 2) (at56 p 3)),
    ivG 1 g 5 lo hi, ivG 1 g 9 lo hi, ivG 1 h 7 lo hi, ivG 1 h 11 lo hi,
    ivG 1 f 37 l r, ivG 1 f 39 l r,
    offG 1 g 37 l r (at56 p 5), offG 1 g 39 l r (at56 p 5),
    offG 1 h 37 l r (at56 p 4), offG 1 h 39 l r (at56 p 4)⟩

def tabG (f g h : Row) (q p i : ℕ) :=
  singleWG (Slice f i) (Slice g i) (Slice h i) q p

theorem ticketG {f g h : Row} {n q : ℕ} (a : Columns n f) (b : Columns n g) (c : Columns n h)
    (s : Small6 q) (p : ℕ) :
    Ticket n (makeWG (rep 128 n) f g h q p) (tabG f g h q p) := by
  let D := digits56 p
  exact ⟨self_packG a s (D 2) (D 3),
    iv_packG b (by decide : 5<400) (D 6) (D 7), iv_packG b (by decide : 9<400) (D 6) (D 7),
    iv_packG c (by decide : 7<400) (D 6) (D 7), iv_packG c (by decide : 11<400) (D 6) (D 7),
    iv_packG a (by decide : 37<400) (D 0) (D 1), iv_packG a (by decide : 39<400) (D 0) (D 1),
    off_packG b (by decide : 37<400) (D 0) (D 1) (D 5), off_packG b (by decide : 39<400) (D 0) (D 1) (D 5),
    off_packG c (by decide : 37<400) (D 0) (D 1) (D 4), off_packG c (by decide : 39<400) (D 0) (D 1) (D 4)⟩

end
end T31.One.Lane.Block
