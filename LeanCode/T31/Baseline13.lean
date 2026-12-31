module
public import T31.Contract13
public import T31.R6.OuterBound

@[expose] public section
set_option maxHeartbeats 1500000
namespace T31.Slip
open Face CaseGeometry Rims Words
noncomputable section

/-- Twice the constant term in integer ticks. The mix48 input
has an odd numerator and cannot be rounded down by a half tick. -/
def start (t : Outer.Table) := 31^2 * t.h.getD 0 0 - 31*t.total 35
theorem exact_start (t : Outer.Table) (len : t.h.length=35) :
    (start t:ℝ) = 2*Fix.sc*t.p.base := by
  rw [Price.base,t.series_eq len,t.ser_one len]
  change (start t:ℝ) = 2*Fix.sc*((31^2*((t.h.getD 0 0:ℝ)/P16.S)-31*(t.total 35/P16.S))/2)
  unfold start
  push_cast
  norm_num [Fix.sc,P16.S]
  <;> ring

/-- The arithmetic jobs describe directed values. Projecting the
auxiliary fees onto the required symmetries avoids a global test over
configurations. Actual agreement is checked where a trace is used. -/
structure Proposal where
  W : T31.Label → ℝ
  C : Fee
  D : Fee
  E : Fee
  T : Fee
  share : T31.Label → T31.Label → T31.Label → ℝ
  spoke : Fee

namespace Proposal
variable {Y : Config} (A : Faceted Y) (d : Proposal)
def odd (f : Fee) : Fee := fun i j => (f i j - f j i)/2
def portion (i j k : T31.Label) :=
  1000000 + (2*d.share i j k - d.share j k i - d.share k i j)/3
def plan (t : Outer.Table) : Plan :=
  ⟨t.p,d.W,d.C,d.D,fun i j => odd d.E i j - Fix.sc*odd d.T i j,odd d.T,
    fun i j => d.portion i j (A.atlas.turn j i),odd d.spoke⟩
theorem sound (t : Outer.Table) (v : t.p.Valid) : (d.plan A t).Valid A := by
  refine ⟨v,?_,?_,?_⟩
  · intro i j k h
    simp only [plan,portion,h.a.next,h.rot.a.next,h.rot.rot.a.next]
    ring
  · intro i j _
    simp only [plan,odd]
    ring
  · intro i j _
    simp only [plan,odd]
    ring
theorem fixed (i j k : T31.Label)
    (h : d.share i j k + d.share j k i + d.share k i j = 3000000) :
    d.portion i j k = d.share i j k := by unfold portion; linarith
theorem preserved (f : Fee) (i j : T31.Label) (h : f i j = -f j i) :
    odd f i j = f i j := by unfold odd; linarith
end Proposal
end
end T31.Slip

-- The local theorem audit includes private lemmas.
