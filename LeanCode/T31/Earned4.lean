module
public import T31.ScalarTerm4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.One.Lane
open Cert
noncomputable section

theorem acceptD {d : Bool} {top j goal : ℕ}
    (h : (bif d then Nat.blt top off else Nat.ble (top+j) goal) = true) :
    if d then top<off else top+j≤goal := by
  cases d
  · exact Nat.le_of_ble_eq_true h
  exact Nat.blt_eq.mp h

theorem scalar_out {p : TP} {a b c j z r : ℕ} {d : Bool} {f X y : ℕ → ℕ}
    (A : Ordered a) (B : Ordered b) (C : Ordered c)
    (lim : p.goal < bad)
    (E : ∀ i, i<4 → f i = if d then 0 else charged p j i)
    (px : X = ps p j r z a b c d)
    (py : y = octN (f 0) (f 1) (f 2) X)
    (v : if d then y 6 < off else y 6 + charged p j 3 ≤ p.goal) : Earned p j (rect a b c) := by
  have w1 : y 6 < bad := by
    split at v
    · exact lt_trans v (by decide : off<bad)
    exact lt_of_le_of_lt (le_trans (Nat.le_add_right ..) v) lim
  rw [py,px] at w1
  have pay := ps_upper A B C (u:=f 0) (w:=f 1) (t:=f 2) (v:=r) (z:=z) (d:=d) (p:=p) (j:=j) w1
  rw [← px] at pay
  have oct := scalar_oct (f 0) (f 1) (f 2) X
  rw [← py] at oct
  cases d
  · simp only [Bool.false_eq_true,if_false] at E v pay
    rw [E 0 (by decide),E 1 (by decide),E 2 (by decide)] at oct
    refine Or.inr ⟨(z:ℝ)/scale,div_nonneg (Nat.cast_nonneg _) scale_pos.le,
      (fun l => (X l:ℝ)),(fun l => (y l:ℝ)),pay,oct,?_⟩
    exact (Nat.cast_add (R:=ℝ) _ _).symm.trans_le (Nat.cast_le.mpr v)
  simp only [if_true] at E v pay
  rw [E 0 (by decide),E 1 (by decide),E 2 (by decide),Nat.cast_zero] at oct
  exact Or.inl ⟨_,_,pay,oct,Nat.cast_lt.mpr v⟩

theorem raw_accept {p : TP} {a b c j : ℕ} (h : rawTerminal p j a b c = true) :
    let r := atN p.refs 160 j
    let d := r.testBit 152
    let f := fun l => bif d then 0 else raw4 (costW p j) l
    let x := ps p j r (atN (r >>> 104) 48 0) a b c d
    let y := octN (f 0) (f 1) (f 2) x
    if d then y 6 < off else y 6 + raw4 (costW p j) 3 ≤ p.goal :=
  acceptD h

theorem ps_eq {p q : TP} {j a b c r z : ℕ} {d : Bool}
    (allowEq : raw4 (costW q j) 4 = raw4 (costW p j) 4) (v : q.values = p.values) :
    ps q j r z a b c d = ps p j r z a b c d := by
  funext l
  have t : allow q j = allow p j := allowEq
  unfold ps
  rw [t]
  simp only [price13,v]

theorem goal_lt {p : TP} {w : Wire} (walk : walk4 p w = true) : p.goal < bad :=
  Nat.lt_succ_of_le (Nat.le_of_ble_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp walk).1).1).1)

theorem earn_q {p q : TP} {a b c j : ℕ} (bound : p.goal < bad)
    (A : Ordered a) (B : Ordered b) (C : Ordered c)
    (test : terminal13 q j a b c = true)
    (eq : get 80 (costW q j) 0 = get 80 (costW p j) 0)
    (h : ∀ i, i<4 → raw4 (costW q j) i = charged p j i)
    (allowEq : raw4 (costW q j) 4 = raw4 (costW p j) 4)
    (vEq : q.values = p.values) (gEq : q.goal = p.goal) :
    keyed p j (rect a b c) ∧ (skip p j = true ∨ Earned p j (rect a b c)) := by
  obtain ⟨u,v⟩ := scalar_test test
  refine ⟨(lowerBits eq (show 72 ≤ 80 by decide)).symm.trans u,?_⟩
  rcases v with v|v
  · have s := congrArg (fun x : ℕ => x.testBit 72) eq
    simp only [get_bit,decide_eq_true (by decide : 72<80),Bool.true_and,mul_zero,zero_add] at s
    exact Or.inl (s.symm.trans v)
  right
  let r := atN q.refs 160 j
  let z := atN (r >>> 104) 48 0
  let d := r.testBit 152
  let X := ps q j r z a b c d
  let f := fun l => bif d then 0 else raw4 (costW q j) l
  let y := octN (f 0) (f 1) (f 2) X
  have xp : X = ps p j r z a b c d := ps_eq allowEq vEq
  have fdef (i) (hi : i<4) : f i = if d then 0 else charged p j i := by
    unfold f
    rw [h i hi]
    cases d <;> rfl
  refine scalar_out (d:=d) (y:=y) A B C bound fdef xp rfl ?_
  have z0 : if d then y 6 < off else y 6 + raw4 (costW q j) 3 ≤ q.goal := raw_accept v
  rw [h 3 (by decide),gEq] at z0
  exact z0

theorem val_of (p : TP) (m : ℕ) : ({p with cost:=m} : TP).values = p.values := rfl
theorem goal_of (p : TP) (m : ℕ) : ({p with cost:=m} : TP).goal = p.goal := rfl
theorem val_pad (p : TP) (n : ℕ) : (pad4 p n).values = p.values := val_of p (p.cost+rep 360 n * inc4)
theorem goal_pad (p : TP) (n : ℕ) : (pad4 p n).goal = p.goal := goal_of p (p.cost+rep 360 n * inc4)

theorem scalar_earned {p : TP} {w : Wire} {a b c j : ℕ} (walk : walk4 p w = true)
    (hj : j<w.n) (A : Ordered a) (B : Ordered b) (C : Ordered c)
    (test : terminal13 (pad4 p w.n) j a b c = true) :
    keyed p j (rect a b c) ∧ (skip p j = true ∨ Earned p j (rect a b c)) := by
  have g := pad_at (walk_paid walk) hj
  exact @earn_q p (pad4 p w.n) a b c j (goal_lt walk) A B C test g.1 g.2.1 g.2.2 (val_pad p w.n) (goal_pad p w.n)
end
end T31.One.Lane
