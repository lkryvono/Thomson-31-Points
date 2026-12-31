module
public import T31.R6.Knots

@[expose] public section
namespace T31.Rims.Outer.Table
open Face Two
set_option maxHeartbeats 1300000
def slack (i : Band) := {i with b0 := i.b0 + 100000000,u := i.u + 100000000}
def multi (t : Table) (L : Radius) (z : ℕ) (i : Band) (cuts : List ℤ) :=
  if cuts.isEmpty then t.span L z i else
    t.span L z (slack i) &&
    Kron.test ((t.B L z).above i.b0) 1700 scaleZ i.a (cuts++[i.b]) &&
    Kron.test ((t.M L z).above i.u) 1700 scaleZ i.a (cuts++[i.b])

theorem last_end (a b : ℤ) (l : List ℤ) : Two.last a (l++[b]) = b := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => exact ih c

theorem upper {a b k : ℤ} {p : RP} {cuts : List ℤ} {r : ℝ} (l : dec a ≤ r) (u : r ≤ dec b)
    (test : Kron.test (p.above k) 1700 scaleZ a (cuts++[b]) = true) :
    p.atR r ≤ k := by
  apply RP.above_ok
  have x := (div_le_iff₀ P16.pos).mp l
  have y := (le_div_iff₀ P16.pos).mp u
  rw [mul_comm] at x y
  refine Kron.test_ok (by decide : 0 < scaleZ) test ?_ ?_
  · norm_num [scaleZ];norm_num [P16.S] at x;exact x
  · rw [last_end];norm_num [scaleZ];norm_num [P16.S] at y;exact y

theorem rails {t : Table} {L : Radius} {z : ℕ} (cert : verify t.h t.raw = true) {i : Band}
    {cuts : List ℤ} (ok : t.multi L z i cuts = true)
    {r : ℝ} (hr : 0<r) (lo : dec i.a ≤ r) (hi : r ≤ dec i.b) :
    (t.c L).Rail z r (dec i.A) (dec i.bl) (dec i.bu) (dec i.ml) (dec i.mu)
      (dec i.ql) (dec i.qu) (dec i.b0) (dec i.l) (dec i.u) := by
  unfold multi at ok
  split at ok
  · exact rail cert ok hr lo hi
  simp only [Bool.and_eq_true] at ok
  have h := rail cert ok.1.1 hr lo hi
  have b := upper lo hi ok.1.2
  have m := upper lo hi ok.2
  rw [B_eq,mul_comm] at b
  rw [M_eq,mul_comm] at m
  exact ⟨h.φ,h.β,h.μ,h.μ2,(le_div_iff₀ P16.pos).mpr b,h.μ0.1,(le_div_iff₀ P16.pos).mpr m⟩
end T31.Rims.Outer.Table
