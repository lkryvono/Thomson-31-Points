module
public import T31.HueLaw
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
structure Rates where
  share : ℕ → ℕ → ℕ → ℕ
  row : ℕ → ℕ → ℕ → ℕ → ℕ

namespace Rates
variable (s : Rates)
def entry (i j k o b : ℕ) :=
  (_root_.Speed.G.get (s.row i j k o) b : ℤ)-(_root_.Speed.G.H : ℤ)

def valid (C : ℕ) :=
  (List.range C).all fun i => (List.range C).all fun j => (List.range C).all fun k =>
    decide (s.share i j k = s.share i k j ∧
      s.share i j k + s.share j k i + s.share k i j = 3000000) &&
    ((List.range C).all fun o => Nat.beq (s.row i j k o) (s.row i j o k) &&
      ((List.range 48).all fun b => decide (s.entry i j k o b = - s.entry j i k o b)))

structure Laws (C : ℕ) : Prop where
  share : ∀ i j k, i<C → j<C → k<C → s.share i j k = s.share i k j ∧
      s.share i j k + s.share j k i + s.share k i j = 3000000
  row : ∀ i j k o, i<C → j<C → k<C → o<C → s.row i j k o = s.row i j o k
  flip : ∀ i j k o b, i<C → j<C → k<C → o<C → b<48 →
    money (_root_.Speed.G.get (s.row i j k o) b) = -money (_root_.Speed.G.get (s.row j i k o) b)

theorem laws {C : ℕ} (ok : s.valid C = true) : s.Laws C := by
  simp only [valid,List.all_eq_true,List.mem_range,Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at ok
  refine ⟨fun i j k hi hj hk => (ok i hi j hj k hk).1,
    fun i j k o hi hj hk ho => ((ok i hi j hj k hk).2 o ho).1,?_⟩
  intro i j k o b hi hj hk ho hb
  have t := congrArg (Int.cast (R:=ℝ)) (((ok i hi j hj k hk).2 o ho).2 b hb)
  simpa only [entry,Int.cast_sub,Int.cast_natCast,Int.cast_neg,money] using t
end Rates

structure Scheme where
  h : Hue
  s : Rates
  bin : ℝ → ℕ
  target : Target

namespace Scheme
variable (d : Scheme)
def palette := d.h.palette d.bin d.target

structure Sound : Prop where
  ink : d.h.Laws
  rates : d.s.Laws d.h.size
  small : ∀ r, d.bin r < 48

variable {Y : Config} (A : Faceted Y)
def args (L : T31.Label → ℕ) : Proposal :=
  let c := color A
  let z := fun i j => c (A.atlas.turn j i)
  ⟨fun i => (d.h.weight (L i):ℝ)/10000000,
   fun i j => d.h.cost (L i) (c j) (z i j),
   fun i j => d.h.debit (c i) (c j) (z i j) (z j i),
   fun i j => d.h.extra (c i) (c j) (z i j) (z j i),
   fun i j => d.h.transfer (z i j) (z j i) (chord Y i j),
   fun i j k => d.s.share (c i) (c j) (c k),
   fun i j => money (_root_.Speed.G.get (d.s.row (c i) (c j) (z j i) (z i j))
                    (d.bin (chord Y i j)))⟩

end Scheme
end G16.Bridge
end
