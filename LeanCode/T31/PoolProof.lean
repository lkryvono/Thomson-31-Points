module
public import T31.Pool5
public import T31.BankInt
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace T31.One.Lane.Fix
open Cert Pool5
noncomputable section
theorem line_eq (q : B4.Pack) (w v : ℕ) :
    Pool5.line q.r.d.k q.r.d.kn q.r.t.mesh w (axis q w 0) (axis q w 1) (axis q w 2) v =
    Fast4.basePage q w v := by
  rfl
theorem line_key {w h : ℕ} (e : get 136 w 0 = get 136 h 0) (k kn : ℕ) (m : Fast4.Row)
    (x y z v : ℕ) :
    Pool5.line k kn m w x y z v = Pool5.line k kn m h x y z v := by
  have K (i : ℕ) (hi : i<3) : atN w 24 i = atN h 24 i := by
    change get 24 w i = get 24 h i
    apply Nat.eq_of_testBit_eq
    intro l
    rw [get_bit,get_bit]
    by_cases t : l<24
    · rw [bit136 e (show 24*i+l<136 by omega)]
    simp [t]
  obtain ⟨_,A,B⟩ := cut136 e
  change at56 (Nat.shiftRight w 80) 0 = at56 (Nat.shiftRight h 80) 0 at B
  have J : every (fun i => bindN (atN w 24 i) fun p =>
    Nat.blt (atN p 12 0) (atN p 12 1) && Nat.ble (atN p 12 1) (Nat.mul (Nat.sub k 1) 128)) 3 =
    every (fun i => bindN (atN h 24 i) fun p =>
    Nat.blt (atN p 12 0) (atN p 12 1) && Nat.ble (atN p 12 1) (Nat.mul (Nat.sub k 1) 128)) 3 := by
    simp only [every,K 0 (by decide),K 1 (by decide),K 2 (by decide)]
  unfold Pool5.line Pool5.gridOK
  simp only [K 0 (by decide),K 1 (by decide),K 2 (by decide),A,B,J]
  <;> try rfl
theorem linked {q : B4.Pack} {g which : Fast4.Row} {p : Pool} {n : ℕ}
    (shared : every (paying q.r.d.k q.r.d.kn q.r.t.mesh p) p.n = true)
    (localOK : every (link q g p which) n = true) : every (bankItem q g) n = true := by
  apply all_ok
  intro i hi
  have h := forall_ok localOK i hi
  simp only [link,bind_eq,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
  obtain ⟨bound,⟨⟨⟨⟨E,X⟩,Y⟩,Z⟩,V⟩⟩ := h
  have good := forall_ok shared _ bound
  simp only [paying,bind_eq] at good
  rw [← fast_item]
  simp only [Fast4.bankItem,bind_eq,← line_eq,X,Y,Z,V]
  rw [line_key E]
  exact good
end
end T31.One.Lane.Fix
