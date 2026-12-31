module
public import T31.Goals
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 T31.Search.Surface.Invoice T31.Search.Packed.Star
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {Y : Config}
def Corresponds (x w : ℕ) :=
  center x = center w ∧ ∃ r : Bool, ∀ j < center x+4,
    letter w j = letter x (bif r then center x+3-j else j)

def InBook (A : Faceted Y) (s : Sheet) (p : T31.Label → ℕ) :=
  ∀ i, ∃ w x v, posted s.words w ∧ s.Match A i w ∧ p i = s.fee w ∧
    Seen A i x v ∧ Corresponds x w

def Dismiss (xs : Registry) :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → ∀ c ∈ xs, c.s.val.key=index A →
    c.s.val.net<0 → ∃ p, InBook A c.s.val p

def Billed (A : Faceted Y) (xs : Registry) (p : T31.Label → ℕ) (B : ℕ) :=
  (∃ c ∈ xs, c.s.val.key=index A ∧ c.s.val.net=(B:ℤ) ∧ InBook A c.s.val p) ∨
  (∃ s ∈ fp, s.1.key=index A ∧ s.1.net=(B:ℤ) ∧ s.1.Reads A p)

def Collected (xs : Registry) (key : ℕ) (a : Menu) :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → index A=key → ∃ p : Charges,
    (∀ l, 0<l → l<4 → 0<a.B l ∧ Billed A xs (p l) (a.B l)) ∧ CoveredFees A a p

end G16.Bridge
end
