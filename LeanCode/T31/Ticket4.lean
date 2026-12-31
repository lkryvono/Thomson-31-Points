module
public import T31.Slots4
public import T31.JumpBlock

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

def makeW (o : ℕ) (f g h : Row) (q p : ℕ) : Slots :=
  let l := at56 p 0
  let r := at56 p 1
  let lo := at56 p 6
  let hi := at56 p 7
  ⟨0, own4 o f q + maxPacked o (iv4 o f 33 (at56 p 2) (at56 p 3)) (iv4 o f 35 (at56 p 2) (at56 p 3)),
    iv4 o g 5 lo hi, iv4 o g 9 lo hi, iv4 o h 7 lo hi, iv4 o h 11 lo hi,
    iv4 o f 37 l r, iv4 o f 39 l r,
    off4 o g 37 l r (at56 p 5), off4 o g 39 l r (at56 p 5),
    off4 o h 37 l r (at56 p 4), off4 o h 39 l r (at56 p 4)⟩

def singleW (f g h : Row) (q p : ℕ) : Slots :=
  let l := at56 p 0
  let r := at56 p 1
  let lo := at56 p 6
  let hi := at56 p 7
  ⟨0, own4 1 f q + max (iv4 1 f 33 (at56 p 2) (at56 p 3)) (iv4 1 f 35 (at56 p 2) (at56 p 3)),
    iv4 1 g 5 lo hi, iv4 1 g 9 lo hi, iv4 1 h 7 lo hi, iv4 1 h 11 lo hi,
    iv4 1 f 37 l r, iv4 1 f 39 l r,
    off4 1 g 37 l r (at56 p 5), off4 1 g 39 l r (at56 p 5),
    off4 1 h 37 l r (at56 p 4), off4 1 h 39 l r (at56 p 4)⟩

def tab (f g h : Row) (q p i : ℕ) :=
  singleW (Slice f i) (Slice g i) (Slice h i) q p

theorem ticket {f g h : Row} {n q : ℕ} (a : Columns n f) (b : Columns n g) (c : Columns n h)
    (s : Small6 q) (p : ℕ) :
    Ticket n (makeW (rep 128 n) f g h q p) (tab f g h q p) := by
  let D := digits56 p
  exact ⟨self_pack a s (D 2) (D 3),
    iv_pack b (by decide : 5<400) (D 6) (D 7), iv_pack b (by decide : 9<400) (D 6) (D 7),
    iv_pack c (by decide : 7<400) (D 6) (D 7), iv_pack c (by decide : 11<400) (D 6) (D 7),
    iv_pack a (by decide : 37<400) (D 0) (D 1), iv_pack a (by decide : 39<400) (D 0) (D 1),
    off_pack b (by decide : 37<400) (D 0) (D 1) (D 5), off_pack b (by decide : 39<400) (D 0) (D 1) (D 5),
    off_pack c (by decide : 37<400) (D 0) (D 1) (D 4), off_pack c (by decide : 39<400) (D 0) (D 1) (D 4)⟩

theorem slots_bind (z : Slots) (k : Slots → Bool) : bindSlots z k = k z := by
  unfold bindSlots
  rw [show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x))]

end
end T31.One.Lane.Block
