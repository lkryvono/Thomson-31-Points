module
public import T31.Certificates.Raw.Raw4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Cert CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

/-- Directed coefficients in increasing endpoint order. On the cyclic reverse the
    two chord arguments are swapped. The sign of D changes with orientation. -/
def billC (c m : ℝ) (v : V) := (c-m*(4+(v 0)^2+(v 1)^2+(v 2)^2))/2
def billU (r m : ℝ) (v : V) := (2*m*v 0)/Real.sqrt (4-r^2) - (2*m*v 1)/r
def billV (r m : ℝ) (v : V) := (2*m*v 0)/Real.sqrt (4-r^2) + (2*m*v 1)/r
def billZ (r m : ℝ) (v : V) := 4*m*v 2/(r*Real.sqrt (4-r^2))
def core (r m c : ℝ) (v : V) (x y D sign : ℝ) :=
  billC c m v + billU r m v * x + billV r m v * y + sign * billZ r m v * D

theorem half_core (Y : Config) (i j k : Label) (v : V) (c m t σ : ℝ) :
    half (coords Y i j k σ) 0 v c 0 m t =
    core (chord Y i j) m c v (product Y j k) (product Y i k) (detY Y i j k) σ := by
  unfold half core billC billU billV billZ
  rw [← real_inner_self_eq_norm_sq v,← T31.Harmonic.dot3_inner v (coords _ _ _ _ _),← T31.Harmonic.dot3_inner v v]
  simp [T31.Harmonic.dot3,coords,div_eq_mul_inv]
  ring

variable {Y : Config} {d : Data}
def signD (dr : ℕ) : ℝ := if dr%2=0 then 1 else -1
def thirdD (d : Data) (dr : ℕ) := if dr%2=0 then labelAt d (dr/2) 2 else labelAt d (dr/2) 3

def bonus (s : Span Y d) (dr : ℕ) : ℝ :=
  let n := dr/2
  let i := (ends d n).1
  let j := (ends d n).2
  let k := thirdD d dr
  if linked d n then core (chord Y i j) (s.atEdge n (weight40 d d.m n))
    (s.atEdge n (weight40 d d.A (opp d n))) (s.vector n) (product Y j k) (product Y i k)
    (detY Y i j k) (signD dr) else 0

def physicalSide (s : Span Y d) (dr : ℕ) : ℝ :=
  let n := dr/2
  let e := ends d n
  let i := thirdD d dr
  residual d Y e.1 e.2 / 2 + signD dr * s.atEdge n (offset56 d n) -
    (s.atEdge n (weight40 d d.w n) / 2) * corner Y e.1 e.2 i +
    vertexPrice Y (angRate d) e i + bonus s dr

theorem side_core (ht : topology d = true) (b : FrameBook Y d) (s : Span Y d)
    {dr : ℕ} (a : dr < 174) : (rates s b).side d Y dr = physicalSide s dr := by
  have n : dr/2 < 87 := by omega
  have eq := (ends_info ht n).2.2
  simp only [Rates.side,rates,eq,physicalSide,bonus,thirdD,signD,Transfer.left,Transfer.right,dst,sorted]
  by_cases k : dr%2=0 <;> by_cases ord : labelAt d (dr/2) 2 < labelAt d (dr/2) 3 <;>
    simp only [k,ord,if_true,if_false,not_true_eq_false,one_mul,neg_mul,b.left _ n,b.right _ n,half_core]
end
end T31.One
