module
public import T31.Close16
public import T31.FastBridge16
public import T31.Batch16

@[expose] public section
namespace G16.Trial.Program
open T31 T31.Axes T31.Labels
noncomputable section
/- The public data are the mode, grid, two signed tables and one
catalogue of 1D pieces. All tree and point data disappear at the join. -/
variable (s : G16.Trial.Program) (c : T31.Axes.Source)
def stock : T31.Trial.Stock := ⟨s.g.translate,s.W,s.T⟩
def rails := T31.Trial.All (fun u =>
  T31.Axes.Segment.ok c s.f s.g.translate s.W (s.pool u).translate) 0 s.dim

def Certified := c.certified = true ∧ s.rails c ∧ s.g.translate.ok = true ∧
  T31.Lanes.keys s.f (T31.Lanes.size s.f) s.T = true
theorem patch {a n : ℕ} (p : s.Patch a n) (h : s.Certified c) :
    s.stock.Patch c s.f a n :=
  fun i l u => Fast.slab (p i l u) c h.1 h.2.1
theorem complete (p : s.Full) (h : s.Certified c) : s.stock.Complete c s.f :=
  T31.Trial.Stock.Patch.full h.2.2.1 h.2.2.2 (s.patch c p h)

variable (z : ℕ → ℕ) (u : ℕ → ℕ → T31.Axes.Partition)

theorem foldf (p : s.Full) (h : s.Certified ((T31.CalA.source z u).signed 5))
    (hf : s.f = true) (hw : s.W = FWage) (ht : s.T = FPrice) :
    ∃ r t, (Fold31.scheme r t).Valid := by
  have a := s.complete _ p h
  rw [stock,hf,hw,ht] at a
  exact T31.CalA.close s.g.translate z u a

theorem edge (p : s.Full) (h : s.Certified ((T31.CalB.source z u).signed 4))
    (hf : s.f = false) (hw : s.W = X2BW) (ht : s.T = X2BT) :
    ∃ r t, TableOK edge1 r t := by
  have a := s.complete _ p h
  rw [stock,hf,hw,ht] at a
  exact T31.CalB.close s.g.translate z u a

theorem near (p : s.Full) (h : s.Certified ((T31.CalC.source z u).signed 4))
    (hf : s.f = false) (hw : s.W = X2CW) (ht : s.T = X2CT) :
    ∃ r t, TableOK nearA r t := by
  have a := s.complete _ p h
  rw [stock,hf,hw,ht] at a
  exact T31.CalC.close s.g.translate z u a
end
end G16.Trial.Program
