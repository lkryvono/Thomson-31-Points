module
public import T31.P16Real

@[expose] public section
namespace T31.Node
open T31.Face
noncomputable section

def H (x y z : ℝ) : ℝ :=
  (285975/1000000) * (2*(x^2*y^2 + y^2*z^2 + z^2*x^2) - (x^2)^2 - (y^2)^2 - (z^2)^2)
    - x^2*y^2*z^2

structure Segment where
  lo : ℝ
  hi : ℝ

def Segment.Valid (I : Segment) : Prop := 519/1000 ≤ I.lo ∧ I.lo < I.hi ∧ I.hi ≤ 10623/10000
def Segment.inside (I : Segment) (x : ℝ) : Prop := I.lo ≤ x ∧ x ≤ I.hi
def Segment.ends (I : Segment) (x : ℝ) : Prop := x = I.lo ∨ x = I.hi
def Segment.pen (I : Segment) : ℝ := (I.hi - I.lo)^2 / 2
def Segment.fee (I : Segment) (k : ℝ) : ℝ := k*(I.hi - I.lo)^2 / 8

abbrev Surface := ℝ → ℝ → ℝ → ℝ

def Upper (I : Segment) (f : ℝ → ℝ) (k : ℝ) : Prop :=
  ∃ g : Jet, ∀ x, I.inside x → g.v x = f x ∧ g.At x ∧ g.dd x ≤ k

def Curves (X Y Z : Segment) (F : Surface) (a b c : ℝ) : Prop :=
  (∀ y z, Y.inside y → Z.inside z → Upper X (fun x => F x y z) a) ∧
  (∀ x z, X.inside x → Z.inside z → Upper Y (fun y => F x y z) b) ∧
  (∀ x y, X.inside x → Y.inside y → Upper Z (fun z => F x y z) c)

def Lifted : Prop :=
  ∀ (X Y Z : Segment) (F : Surface) (a b c β T : ℝ),
    X.Valid → Y.Valid → Z.Valid → 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ β →
    Curves X Y Z F a b c →
    (∀ x y z, X.ends x → Y.ends y → Z.ends z →
      T + X.fee a + Y.fee b + Z.fee c + β*(H x y z + X.pen + Y.pen + Z.pen) ≤ F x y z) →
    ∀ x y z, X.inside x → Y.inside y → Z.inside z → 0 ≤ H x y z → T ≤ F x y z

def SupportOK : Prop := ∀ x y z : ℝ, P16.Domain x y z → 0 ≤ H x y z

end
end T31.Node
