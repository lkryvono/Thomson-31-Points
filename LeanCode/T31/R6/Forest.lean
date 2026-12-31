module
public import T31.R6.Range
public import T31.R6.Order

@[expose] public section
namespace T31.Rims
open Face
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
/-- Each reference is either zero (support exclusion), a one-based box number
or a pointer to eight child references. A pointer need not occur in any order.
The depth argument bounds traversal even on malformed inputs. -/
structure Forest where
  B : Bank
  take : ℕ → UnitBox
  n : ℕ
  link : ℕ → ℕ
namespace Forest
variable (F : Forest)
def pay (D : Plan) (j : ℕ) := F.B.pay D (F.take j)
def terminal (q : Block) (e j : ℕ) :=
  if Nat.beq j 0 then reject e q
  else Nat.ble j F.n && inside F.B e q (F.take (Nat.sub j 1))
def walk : ℕ → Block → ℕ → Bool
  | 0,q,i => q.empty 0 || F.terminal q 0 (F.link i)
  | e+1,q,i => q.empty (e+1) ||
      (let j := F.link i
       if Nat.blt j 32768 then F.terminal q (e+1) j
       else both fun x => both fun y => both fun z =>
         walk e (q.sub e x y z) (Nat.add (Nat.sub j 32768) (bits x y z)))
def check (i : ℕ) := F.walk 6 (root i) i
noncomputable section
variable {F} {D : Plan} {r u v : ℝ} {e j : ℕ} {q : Block}
structure Verified (F : Forest) (D : Plan) : Prop where
  plan : D.Ready
  bank : F.B.Valid D
  good : Walk (F.pay D) 0 F.n
theorem Verified.leaf (h : F.Verified D) (p : On q e r u v)
    (test : F.terminal q e j = true) : D.goal r u v := by
  unfold terminal at test
  split at test
  · exact (p.live_support test).elim
  rename_i hj
  simp only [Nat.beq_eq] at hj
  rw [Bool.and_eq_true,Nat.ble_eq] at test
  exact p.goal h.bank h.plan (h.good (j-1) (by omega) (by omega)) test.2

theorem Verified.safe (h : F.Verified D) (p : On q e r u v)
    (test : F.walk e q j = true) : D.goal r u v := by
  induction e generalizing q j with
  | zero =>
    rw [walk,p.live,Bool.false_or] at test
    exact h.leaf p test
  | succ e ih =>
    rw [walk,p.live,Bool.false_or] at test
    dsimp only at test
    split at test
    · exact h.leaf p test
    obtain ⟨x,hx⟩ := p.a.half
    obtain ⟨y,hy⟩ := p.b.half
    obtain ⟨z,hz⟩ := p.c.half
    exact ih (q:=q.sub e x y z) ⟨hx,hy,hz,p.dom,p.ru,p.uv⟩
      (both_ok (both_ok (both_ok test x) y) z)

theorem complete (h : F.Verified D) (run : Walk F.check 0 3375) : D.Sorted := by
  intro r u v d a b
  obtain ⟨i,u0,p⟩ := place d a b
  exact h.safe p (run _ (by omega) u0)

theorem finish (h : F.Verified D) (run : Walk F.check 0 3375)
    (ok : (D.t.c D.L).price.Valid)
    (base : (D.p.book.plane.base:ℝ) ≤ P16.S*(D.t.c D.L).price.base) :
    Faces D.p.book.plane :=
  Plan.faces h.plan (complete h run) ok base
end
end Forest
end T31.Rims
