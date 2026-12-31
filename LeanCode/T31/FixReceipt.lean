module
public import T31.FixInvoice

@[expose] public section

namespace T31.One.Lane.Fix
open Cert Face Set
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

variable {q : B4.Pack} {a b c v : ℕ} {r s t : ℝ}

theorem split_key (key : get 72 v 0 = rect a b c) (u : a < 2^24) (p : b < 2^24)
    (w : c < 2^24) : atN v 24 0 = a ∧ atN v 24 1 = b ∧ atN v 24 2 = c := by
  rw [get0] at key
  norm_num [rect,fetch] at key u p w ⊢
  exact ⟨by omega,by omega,by omega⟩

private theorem payload (h d m n : ℕ) (k l r : Bool)
    (test : (bif k then Nat.blt h big || Nat.blt d big else l && Nat.beq m n && r) = true)
    (q : big ≤ h ∧ big ≤ d) : k = false ∧ m = n := by
  cases k
  · exact ⟨rfl,Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp test).1).2⟩
  · simp only [cond_true,Bool.or_eq_true,Nat.blt_eq] at test
    exact (test.elim (not_lt.mpr q.1) (not_lt.mpr q.2)).elim

theorem box_imp {d : Data} {mesh ax : ℕ → ℕ} {v : ℕ} (ok : boxOK d mesh ax v = true) :
    let a := cellAt mesh (atN v 24 0)
    let b := cellAt mesh (atN v 24 1)
    let c := cellAt mesh (atN v 24 2)
    big ≤ top a b c ∧ big ≤ support (top a b c) a b c →
    v.testBit 72 = false ∧ at56 (Nat.shiftRight v 80) 0 = Nat.add (Nat.add (penalty a b c) (penalty b c a)) (penalty c a b) := by
  have data := (Bool.and_eq_true_iff.mp ok).2
  dsimp only at data
  have t := payload _ _ _ _ _ _ _ data
  exact t

theorem cell_range (q : B4.Pack) (a : ℕ) :
    val (cellAt q.r.t.mesh a).r.l = lowerAt q a ∧ val (cellAt q.r.t.mesh a).r.h = upperAt q a :=
  ⟨val_big _,val_big _⟩

theorem pen_axis (h : lowerAt q a ≤ upperAt q a) (y : s ∈ Icc (lowerAt q b) (upperAt q b))
    (z : t ∈ Icc (lowerAt q c) (upperAt q c)) :
    PenSlice (lowerAt q a) (upperAt q a) s t
      (penalty (cellAt q.r.t.mesh a) (cellAt q.r.t.mesh b) (cellAt q.r.t.mesh c)) := by
  rcases h.eq_or_lt with e|e
  · exact .inl ⟨e,Nat.cast_nonneg _⟩
  right
  refine ⟨e,chargeH ..,div_nonneg (Nat.cast_nonneg _) scale_pos.le,
    fun _ m => loss_bound (at_mesh m) (at_mesh y) (at_mesh z),?_⟩
  obtain ⟨p,r⟩ := cell_range q a
  rw [← p,← r]
  apply (charge_bound ..).resolve_right
  intro hl
  have s := val_mono hl.le
  rw [p,r] at s
  exact e.not_ge s

theorem row_of {ax : ℕ → ℕ} (pass : boxOK q.r.d q.r.t.mesh ax v = true)
    (key : get 72 v 0 = rect a b c)
    (x : InRange (meshVal q.r.t) r a) (y : InRange (meshVal q.r.t) s b)
    (z : InRange (meshVal q.r.t) t c) (dom : P16.Domain r s t) :
    SupportRow q a b c v := by
  have p := box_imp pass
  dsimp only at p
  obtain ⟨e,f,g⟩ := split_key key x.2.2.1 y.2.2.1 z.2.2.1
  rw [e,f,g] at p
  have hi := gram_le_one (lt_of_lt_of_le (by norm_num) dom.1.1)
    (lt_of_le_of_lt dom.1.2 (by norm_num)) (lt_of_lt_of_le (by norm_num) dom.2.1.1)
    (lt_of_le_of_lt dom.2.1.2 (by norm_num)) (v:=t)
  have cut := support_det dom
  have R : r ∈ Icc (lowerAt q a) (upperAt q a) := ⟨x.1,x.2.1⟩
  have S : s ∈ Icc (lowerAt q b) (upperAt q b) := ⟨y.1,y.2.1⟩
  have T : t ∈ Icc (lowerAt q c) (upperAt q c) := ⟨z.1,z.2.1⟩
  obtain ⟨bit,amt⟩ := p (feasible (at_mesh R) (at_mesh S) (at_mesh T) cut.1 cut.2.1 hi)
  unfold SupportRow
  change at56 (v >>> 80) 0 = penalty _ _ _ + penalty _ _ _ + penalty _ _ _ at amt
  rw [amt,Nat.cast_add,Nat.cast_add]
  exact ⟨bit,_,_,_,le_rfl,fun _ m _ n => pen_axis (R.1.trans R.2) m n,
    fun _ m _ n => pen_axis (S.1.trans S.2) m n,fun _ m _ n => pen_axis (T.1.trans T.2) m n⟩
end
end T31.One.Lane.Fix

-- The local theorem audit includes private lemmas.
