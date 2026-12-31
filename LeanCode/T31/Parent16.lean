module
public import T31.Inherit16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed Face
noncomputable section

def share (N B b j : ℕ) :=
  shareLoss (at64 (pos N j (lowerIndex b j)) 0) (at64 (pos N j (upperIndex b j)) 0)
    (at64 (pos N j 0) 0) (at64 (pos N j 2) 0) (penalty B b) (penalty B 8)
def borrow (N B b : ℕ) :=
  Nat.blt 0 (penalty B 8) && Nat.blt (penalty B b) (2^59) && every (share N B b) 3

variable {f : Bool} {N D W V B b n T l j : ℕ} {u : Face.Branch}

theorem sliced {x : ℕ} (a : Line f N D W b x j u) (p : Line f N D W 8 x j u)
    (z : share N B b j = true) : Face.P16.Slice a.I p.I (penalty B b) (penalty B 8) :=
  slice_ok z rfl rfl rfl rfl

variable {i d k : Face.Branch}
theorem reusable
    (a : Line f N D W b (row T l) 0 i)
    (y : Line f N D W b (row T l) 1 d)
    (z : Line f N D W b (row T l) 2 k)
    (p : Line f N D W 8 (row T l) 0 i)
    (q : Line f N D W 8 (row T l) 1 d)
    (r : Line f N D W 8 (row T l) 2 k)
    (g : lossCheck f N D W B 8 = true) (h : borrow N B b = true) :
    ∃ U V Y, Face.P16.Axis i d k a.I y.I z.I (Fix.v (center f W)) (Fix.v (radius f W)) U ∧
       Face.P16.Axis d k i y.I z.I a.I (Fix.v (center f W)) (Fix.v (radius f W)) V ∧
       Face.P16.Axis k i d z.I a.I y.I (Fix.v (center f W)) (Fix.v (radius f W)) Y ∧
       (a.I.err U+y.I.err V+z.I.err Y)*Face.P16.S ≤ (penalty B b:ℝ) := by
  rw [lossCheck,Bool.and_eq_true] at g
  simp only [borrow,Bool.and_eq_true,Nat.blt_eq] at h
  obtain ⟨ax,ay,az,hl⟩ := (slab f N D W B 8).geom_sound p.bound q.bound r.bound g.2
  have x0 := sliced a p (all_true h.2 0 (by decide))
  have x1 := sliced y q (all_true h.2 1 (by decide))
  have x2 := sliced z r (all_true h.2 2 (by decide))
  exact ⟨_,_,_,ax.restrict x0 x1 x2,ay.restrict x1 x2 x0,az.restrict x2 x0 x1,
    Face.P16.inherited x0 x1 x2 h.1.1 hl⟩
end
end T31.Lanes
