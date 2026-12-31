module
public import T31.Walk10
@[expose] public section
/-! Universal one-axis tables as a tree parallel to the records, and the Boolean of all records of one edge. -/
noncomputable section
namespace Node10
/-- one knot interval k that meets the block in at least two nodes: hh = bit 575 of its nodes (closed interval), u = its table -/
structure Piece10 where
  (k hh : Nat) (u : Uni)
/-- block (l, I): Y = the 17 words P_(j+8)(t)+1, j < 17, at 5184 j (each nine lanes of 576 bits); ps = the pieces; lo, hi = blocks (l+1, 2I), (l+1, 2I+1) -/
inductive TreeU where
  | nil
  | node (Y : Nat) (ps : List Piece10) (lo hi : TreeU)
def word17 (Y j : Nat) : Nat := Nat.mod (Nat.shiftRight Y (Nat.mul 5184 j)) (Nat.pow 2 5184)
/-- `one r` = limits of the record, `piece l r Y p` = compare on one piece. A record without a table is refused. -/
def rowsOK (one : Nat → Bool) (piece : Nat → Nat → Nat → Piece10 → Bool) (U : TreeU) : Tree1 → Nat → Bool :=
  TreeU.rec (motive := fun _ => Tree1 → Nat → Bool) (fun t _ => Tree1.rec (motive := fun _ => Bool) true (fun _ _ _ _ _ => false) t)
    (fun Y ps _ _ hl hh t l => Tree1.rec (motive := fun _ => Bool) true
      (fun r lo hi _ _ => one r && ps.all (piece l r Y) && hl lo (Nat.succ l) && hh hi (Nat.succ l)) t) U
end Node10
