module
public import T31.Signed16
public import T31.LabelLaw
public import T31.Fold17

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Axes
open Rims Outer Face Lanes
noncomputable section

def four (P : Book) : Labels.Functions :=
  ⟨(P 1).funR,(P 2).funR,(P 3).funR,(P 4).funR⟩
theorem four_eq (P : Book) {k : ℕ} (h : k<9) (r : ℝ) :
    (four P).corner k r = fee (signs P 4) k r := by
  interval_cases k <;>
    norm_num [four,Labels.Functions.corner,Labels.digit,Labels.blank,Labels.transfer,fee,signs,zero_at,neg_at]

namespace Source
variable (c : Source) (p : Program) (B : Labels.Vec) (b : ℤ)
def signed (d : ℕ) := {c with P := signs c.P d}
def table (p : Program) (B : Labels.Vec) (b : ℤ) : Labels.Rates :=
  ⟨b,wage p.W,B,prices false p.T⟩
def limits (l u : Partition) :=
  (c.P 1).limited B.a l u && (c.P 2).limited B.b l u &&
  (c.P 3).limited B.c l u && (c.P 4).limited B.d l u
def ready (l u : Partition) :=
  c.health && c.outer.baseline (b+3855308390000) && c.limits B l u && (c.signed 4).check false p

theorem table_ok {l u : Partition} (h : c.ready p B b l u = true) :
    Labels.TableOK (table p B b) (c.outer.c c.L).price (four c.P) := by
  simp only [ready,limits,Bool.and_eq_true] at h
  obtain ⟨⟨⟨v,d⟩,⟨⟨⟨a1,a2⟩,a3⟩,a4⟩⟩,z⟩ := h
  refine ⟨c.valid v,?_,?_,?_⟩
  · have e := c.base v d
    change (b:ℝ) ≤ _
    norm_num [P16.S] at e ⊢
    linarith only [e]
  · intro r hr
    exact ⟨Duo.bound a1 hr,Duo.bound a2 hr,Duo.bound a3 hr,Duo.bound a4 hr⟩
  · intro i j k hi hj hk r t v d
    simp only [table,P16.score,P16.corner,four_eq c.P (Nat.mod_lt i (by decide : 0<9)),
      four_eq c.P (Nat.mod_lt j (by decide : 0<9)),four_eq c.P (Nat.mod_lt k (by decide : 0<9))]
    exact (c.signed 4).raw_ok p z i j k hi hj hk r t v d

def foldReady (Q : ℕ → ℤ) :=
  c.health && c.outer.baseline (58*b+3855308380640) &&
  every (fun i => decide (10000000000*Q i ≤ -2*FP.πup*wage p.W i)) 6 &&
    (c.signed 5).check true p

theorem fold_valid {Q : ℕ → ℤ} (h : c.foldReady p b Q = true) :
    (FP.Fold.mk (c.outer.c c.L).price (wage p.W) (fee (signs c.P 5))
      (prices true p.T) b Q).Valid := by
  simp only [foldReady,Bool.and_eq_true] at h
  obtain ⟨⟨⟨v,d⟩,tests⟩,z⟩ := h
  refine ⟨c.valid v,?_,?_,?_,(c.signed 5).fold_ok p z⟩
  · have e := c.base v d
    norm_num [FP.V,P16.S] at e ⊢
    linarith only [e]
  · intro i hi
    exact ⟨Int.natCast_nonneg _,of_decide_eq_true (all_true tests i hi)⟩
  · intro i hi j hj r
    exact flip c.P (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj) r

end Source
end
end T31.Axes
