module
public import T31.Quotes13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Tariff
open Search Search.Packed Search.Packed.Star CaseGeometry Words Net
noncomputable section

/-- A common schedule for all locations, full degrees and completed key words.
The check only touches completions of keys actually printed in the job. -/
structure Book where
  B : ℕ → ℕ
  cost : ℕ → ℕ → ℕ → ℕ → ℕ

namespace Book
variable (a : Book) (t : Tables31) (T : Target) (b : Size31) (d : Data31)
def test (q v : ℕ) :=
  let r := q%256
  visits (f4 r) (f7 r)
    (fun w => Nat.ble (a.B (laneNo r)*v) (10000000*a.cost (laneNo r) (typ r) (height r) w))
    (height r) (q/256) 1 0
def entry (i : ℕ) :=
  !d.price.testBit (64*i+63) || a.test (field d.price (64*i) 29) (field d.price (64*i+29) 24)
def check := (List.range b.entries).all (a.entry d)

def full (order : Fin 31 ≃ Label) (p : Label → ℕ) (l : ℕ) :=
  ∀ i : Fin 31, ∀ u, Cyclic T i.val u →
    a.cost l (location t i.val) (T.deg i.val) (numeral (fun j => T.deg (u j)-3) (T.deg i.val))
      ≤ p (order i)

variable {a t T b d} {order : Fin 31 ≃ Label} {p : Label → ℕ} {l : ℕ}

theorem matched (ok : a.check b d = true) {q v : ℕ} (pub : published b d q v) :
    a.test q v = true := by
  obtain ⟨i,hi,mark,rfl,rfl⟩ := pub
  have z := List.all_eq_true.mp ok _ (List.mem_range.mpr hi)
  unfold tagged at mark
  simpa only [entry,mark,Bool.not_true,Bool.false_or] using z

theorem dom (ok : a.check b d = true) (hl : l<4) (good : a.full t T order p l)
    (i : Fin 31) (q v : ℕ) (h : allows t T l i.val q) (e : published b d q v) :
    a.B l * v ≤ 10000000 * p (order i) := by
  obtain ⟨u,z,f,g,cy,bf,bg,H,rfl⟩ := h
  have y := matched ok e
  have x := decode t i.val (numeral z (T.deg i.val)) hl bf bg (T.degrees _ i.isLt)
  dsimp only at x
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := x
  unfold test at y
  dsimp only at y
  rw [e0,e1,e2,e3,e4,e5] at y
  have z' := arrived cy.1.bound H y
  rw [Nat.one_mul,Nat.zero_add,Nat.ble_eq] at z'
  exact z'.trans (Nat.mul_le_mul_left _ (good i u cy))

def bill (ok : a.check b d = true) (hl : l<4) (pos : 0<a.B l) (good : a.full t T order p l) :
    LaneBudget (allows t T) (published b d) l :=
  ⟨a.B l,order,p,pos,dom ok hl good⟩

theorem settle (ok : a.check b d = true)
    (inputs : ∀ l, l<4 → 0<a.B l ∧ ∃ order p, a.full t T order p l ∧ ∑ i, p i ≤ a.B l) :
    Star.PriceOK t T b d := by
  apply Words.prices
  intro l hl
  obtain ⟨pos,o,u,h,z⟩ := inputs l hl
  exact ⟨bill ok hl pos h,z⟩
end Book
end
end T31.Tariff
