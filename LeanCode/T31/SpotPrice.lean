module
public import T31.Spot4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

open Form
variable {q : B4.Pack} {a b c i : ℕ}

def spotR (q : B4.Pack) (i j k u v : ℕ) :=
  spot (fees q.r.d (dir q.r.d i j) (meshVal q.r.t k)) (meshVal q.r.t k)
    (meshVal q.r.t u) (meshVal q.r.t v)

theorem one_spot (fee : EdgeFees q) (hi : i<58) {j x y z r : ℕ} (hj : j<3)
    (h : QuadSpot q.r.t q.pg r j x y z) :
    PointGeo q.pg j r (spotR q i j x y z) ∧
    ∀ v, Atom q i j (read168 (coordAt q.pg j) r) v → PinNode v (spotR q i j x y z) := by
  rw [h.1]
  exact ⟨h.2 _,fun v a => fee i hi j hj x v a _ _⟩

theorem spot_price (geo : SpotGeo q.r.t q.pg) (fee : EdgeFees q) (hi : i<58)
    (u : Ordered a) (v : Ordered b) (w : Ordered c) :
    CornerData q i (rect a b c) (dueCube (billP q.r.d i) (lows q a b c) (highs q a b c) off)
      (cubeH (lows q a b c) (highs q a b c)) := by
  intro k hk r hr eq
  rw [end_key u v w hk] at eq
  obtain ⟨s,h0,h1,h2⟩ := geo r hr _ _ _ (end_ok ..) (end_ok ..) (end_ok ..) eq
  let x := endAt a k
  let y := endAt b (k/2)
  let z := endAt c (k/4)
  let E := fun j : ℕ => if j=0 then spotR q i 0 x y z else if j=1 then spotR q i 1 y z x
    else spotR q i 2 z x y
  have t : ∀ j, j<3 → PointGeo q.pg j r (E j) ∧
      ∀ p, Atom q i j (read168 (coordAt q.pg j) r) p → PinNode p (E j) := by
    intro j hj
    interval_cases j
    · exact one_spot fee hi (by decide : 0<3) h0
    · exact one_spot fee hi (by decide : 1<3) h1
    exact one_spot fee hi (by decide : 2<3) h2
  refine ⟨?_,E,?_,fun j hj => (t j hj).1,fun j hj => (t j hj).2⟩
  · simp only [cornerOf,cubeH,
      show lows q a b c 0 = lowerAt q a from rfl,
      show lows q a b c 1 = lowerAt q b from rfl,
      show lows q a b c 2 = lowerAt q c from rfl,
      show highs q a b c 0 = upperAt q a from rfl,
      show highs q a b c 1 = upperAt q b from rfl,
      show highs q a b c 2 = upperAt q c from rfl,end_mix]
    exact s
  · simp only [cornerOf,dueCube,
      show lows q a b c 0 = lowerAt q a from rfl,
      show lows q a b c 1 = lowerAt q b from rfl,
      show lows q a b c 2 = lowerAt q c from rfl,
      show highs q a b c 0 = upperAt q a from rfl,
      show highs q a b c 1 = upperAt q b from rfl,
      show highs q a b c 2 = upperAt q c from rfl,end_mix]
    change _ = (off:ℝ) - scale * ((spotR q i 0 x y z).cost _ +
      (spotR q i 1 y z x).cost _ + (spotR q i 2 z x y).cost _)
    simp only [spotR,spot_eq]
    rfl

end
end T31.One.Lane
