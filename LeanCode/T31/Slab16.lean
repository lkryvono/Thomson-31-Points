module
public import T31.WeightGate16
public import T31.Tips16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed
open Face (Interval Jet Branch)
noncomputable section

def coord (N j k : ℕ) := Fix.v (at64 (pos N j k) 0)
def span (N b j : ℕ) :=
  Set.Icc (coord N j (lowerIndex b j)) (coord N j (upperIndex b j))
def strip (N D b j : ℕ) : Fix.Block :=
  let ix := Nat.add (Nat.mul 2 j) (lowerIndex b j)
  let c := F.cell D ix
  let L := at64 (pos N j (lowerIndex b j)) 0
  let U := at64 (pos N j (upperIndex b j)) 0
  ⟨if Nat.beq b 8 then F.union c (F.cell D (Nat.add ix 1)) else c,Fix.side (Fix.input ⟨L,U⟩)⟩
def slab (f : Bool) (N D W B b : ℕ) : Fix.Slab :=
  ⟨strip N D b 0,strip N D b 1,strip N D b 2,at64 B (3*b),at64 B (3*b+1),
    center f W,radius f W,penalty B b⟩
def lossCheck (f : Bool) (N D W B b : ℕ) :=
  Nat.blt (penalty B b) (2^59) && (slab f N D W B b).geometry

structure Line (f : Bool) (N D W b x j : ℕ) (i : Branch) : Prop where
  width : coord N j (lowerIndex b j) < coord N j (upperIndex b j)
  domain : span N b j ⊆ Set.Icc (0.5:ℝ) 1.1
  smooth : ∀ r ∈ span N b j, i.At r
  cell : ∀ r ∈ span N b j, Fix.Cell (strip N D b j).cell i r
  node : ∀ t, isEnd b j t → Fix.Node (pos N j t) i (coord N j t)
  transfer : ∀ t, isEnd b j t → Fix.amt (pay f N W x j t) ≤ Face.P16.S*i.tr.v (coord N j t)
  wt : Face.P16.S*i.w = wtAt W x j

variable {f : Bool} {N D W V B b n T x j : ℕ} {i : Branch}
namespace Line
variable (h : Line f N D W b x j i)
def I : Interval := ⟨_,_,h.width⟩
include h
theorem short {r : ℝ} (a : r ∈ span N b j) : (Jet.dot.v r)^2 < 1 := by
  obtain ⟨p,q⟩ := h.domain a
  change (1-r^2/2)^2 < 1
  have t : 0 < 1-r^2/2 := by nlinarith
  nlinarith [mul_pos (by nlinarith : 0 < r^2/2) (by linarith : 0 < 2-r^2/2)]
theorem bound : Fix.Bound (strip N D b j) i h.I := by
  refine ⟨⟨?_,?_,fun _ p => h.short p,h.smooth,h.cell⟩,⟨rfl,rfl⟩⟩
  · intro r hr
    exact Fix.Mem.side (show Fix.Mem (Fix.input ⟨at64 (pos N j (lowerIndex b j)) 0,
      at64 (pos N j (upperIndex b j)) 0⟩) r from fun _ => hr)
  · intro r hr; exact lt_of_lt_of_le (by norm_num : (0:ℝ)<0.5) (h.domain hr).1
theorem pick {r : ℝ} (a : h.I.tip r) : ∃ t, isEnd b j t ∧ r = coord N j t := by
  rcases a with a|a
  · exact ⟨_,Or.inl rfl,a⟩
  · exact ⟨_,Or.inr rfl,a⟩
end Line
end
end T31.Lanes
