module
public import T31.TwoSide
@[expose] public section
namespace T31.Two
def longP (W : List Int) : Nat → List (List Int) → List Nat → Poly → Poly → Poly
  | _, [], _, _, _ => []
  | k, g :: G, t, a, b => add (smul (rowC k 0 g W + 2 ^ 122 * Int.ofNat (headL t)) (add [2] a))
      (longP W (k + 1) G (tailL t) b (sub (mul [2, -1] b) a))

/-- The inequality with the bound `E / 2^20`; `P0 = p_0`, `P1 = ∑ p_l` in units `1 / S`. -/
def longPoly (W : List Int) (S P0 P1 : Int) (D : Node) (t : List Nat) (E : Int) : Poly :=
  add [S * 1000000 * 2 ^ 102 * (2 ^ 60 * D.N + D.lam * D.h),
      D.σ * (2 ^ 162 * (14500000 * (29 * P0 - P1) - 385530839 * S) + 2 ^ 102 * 58 * 1000000 * S * D.m
        - 2 ^ 142 * S * 1000000 * E)]
    (odd (smul (-(S * 1000000 * D.σ)) (longP W 0 D.G t [2] [2, -1])))

/-- The test for `a / d ≤ v ≤ 2`. -/
def longOK (W : List Int) (S P0 P1 : Int) (D : Node) (t : List Nat) (E d a : Int) (l : List Int) : Bool :=
  colsOK D && (Nat.ble t.length D.G.length && (decide (0 < D.σ) && (decide (0 < D.N) && (decide (0 < d) && (decide (2 * d ≤ last a l) &&
    posCuts (longPoly W S P0 P1 D t E) d a l)))))

end T31.Two
