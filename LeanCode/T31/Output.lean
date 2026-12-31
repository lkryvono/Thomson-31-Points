module
meta import T31Reader
public import T31.Linear
public import T31.Trial
public import T31.Edit
public import T31.Keys

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 48000
namespace T31.Search.Packed
noncomputable section

def form (t : Tables31) (s : State31) (h : Hints31) (p : Move31) : Edit :=
  ⟨s,h.width,leftEnd31 t s h p,h.b,Words.chosen h.width h.todo,Words.hole h.width h.code⟩

variable (t : Tables31) (s : State31) (w b x l c : Nat) (p : Move31)

theorem numbered (s : State31) : rows s 31 = 0 := rfl
def exposed (w a b c wh other qa qb ta tb : Nat) :=
  let lt := cut qa ta &&& wh
  let rt := cut tb qb &&& wh
  let tri := flip w (nz w (lt ^^^ rt))
  let ad := flip w (nz w (c &&& lt))
  let bd := flip w (nz w (c &&& rt))
  let single := cut wh ((a &&& flip w ad) ||| (b &&& flip w bd)) ||| c
  other ||| (single &&& flip w tri)

theorem exposedEq (d : Edit) : d.opened =
    exposed d.w d.a d.b d.c d.wh d.other (d.out d.a) (d.out d.b) (d.back d.a) (d.back d.b) := by
  kernel_rfl

theorem openSplit (A B C H : Nat) : partopened t s (args w b x l c) p A B C H =
    exposed w A B C
      (partwh t s (args w b x l c) p A B C H) (partother t s (args w b x l c) p A B C H)
      (partqa t s (args w b x l c) p A B C H) (partqa t s (args w b x l c) p B B C H)
      (partta t s (args w b x l c) p A B C H) (partta t s (args w b x l c) p B B C H) := by
  have g := generalOpen t s w b x l c p A B C
      (partwh t s (args w b x l c) p A B C H) (partother t s (args w b x l c) p A B C H)
      (partqa t s (args w b x l c) p A B C H) (partqa t s (args w b x l c) p B B C H)
      (partta t s (args w b x l c) p A B C H) (partta t s (args w b x l c) p B B C H) 4294967295
  rewrite [nzEq,flipEq] at g
  exact g

theorem openPiece (A B C H : Nat) : partopened t s (args w b x l c) p A B C H =
    (Edit.mk s w A B C H).opened := by
  rewrite [openSplit,stepwh,stepother,stepqa,stepqa,stepta,stepta,exposedEq]
  kernel_rfl

theorem openPlain : pinopened t s (args w b x l c) p =
    (Edit.mk s w (endPlain t s (args w b x l c) p) b (Words.chosen w x) (Words.hole w c)).opened := by
  rewrite [←openPiece t s w b x l c p]
  kernel_rfl
theorem openRaw :
    pinopened t s (args w b x l c) p = (form t s (args w b x l c) p).opened := by
  unfold form
  rewrite [endRestore]
  exact openPlain _ _ _ _ _ _ _ _
theorem upto {n : Nat} {P : Nat → Prop} (last : P n) (prior : ∀ j, j<n → P j) :
    ∀ j, j<n+1 → P j := by
  intro j hj
  by_cases q : j=n
  · exact q.symm ▸ last
  · exact prior j (by omega)

theorem putRaw (j : Nat) (hj : j<31) :
    rows (branch31 t s (args w b x l c) p) j = (form t s (args w b x l c) p).put j := by
  unfold form
  rewrite [smoothEq,endRestore]
  revert j
  iterate 31
    apply upto
    · kernel_rfl
  intros
  omega

end
end T31.Search.Packed
