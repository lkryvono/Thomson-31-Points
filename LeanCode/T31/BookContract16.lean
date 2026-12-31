module
public import T31.Contract16
public import T31.BookRaw16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Trial.Book
open Rims Outer Face Lanes Axes
noncomputable section
variable (p : Trial.Book) (c : Axes.Source) (B : Labels.Vec) (b : ℤ)
def table : Labels.Rates := ⟨b,wage p.W,B,prices false p.T⟩
def ready (l u : Partition) :=
  c.health && c.outer.baseline (b+3855308390000) && c.limits B l u && p.check (c.signed 4) false

theorem table_ok {l u : Partition} (h : p.ready c B b l u = true) :
    Labels.TableOK (table p B b) (c.outer.c c.L).price (four c.P) := by
  simp only [ready,Axes.Source.limits,Bool.and_eq_true] at h
  obtain ⟨⟨⟨v,d⟩,⟨⟨⟨a1,a2⟩,a3⟩,a4⟩⟩,z⟩ := h
  refine ⟨c.valid v,?_,?_,?_⟩
  · have e := c.base v d
    change (b:ℝ) ≤ _
    norm_num [P16.S] at e ⊢
    linarith only [e]
  · intro r hr
    exact ⟨Duo.bound a1 hr,Duo.bound a2 hr,Duo.bound a3 hr,Duo.bound a4 hr⟩
  · intro i j k hi hj hk r t v d
    simp only [Trial.Book.table,P16.score,P16.corner,four_eq c.P (Nat.mod_lt i (by decide : 0<9)),
      four_eq c.P (Nat.mod_lt j (by decide : 0<9)),four_eq c.P (Nat.mod_lt k (by decide : 0<9))]
    exact p.raw_ok z i j k hi hj hk r t v d

def foldReady (Q : ℕ → ℤ) :=
  c.health && c.outer.baseline (58*b+3855308380640) &&
  every (fun i => decide (10000000000*Q i ≤ -2*FP.πup*wage p.W i)) 6 &&
    p.check (c.signed 5) true

theorem fold_valid {Q : ℕ → ℤ} (h : p.foldReady c b Q = true) :
    (FP.Fold.mk (c.outer.c c.L).price (wage p.W) (fee (signs c.P 5))
      (prices true p.T) b Q).Valid := by
  simp only [foldReady,Bool.and_eq_true] at h
  obtain ⟨⟨⟨v,d⟩,tests⟩,z⟩ := h
  refine ⟨c.valid v,?_,?_,?_,p.fold_ok z⟩
  · have e := c.base v d
    norm_num [FP.V,P16.S] at e ⊢
    linarith only [e]
  · intro i hi
    exact ⟨Int.natCast_nonneg _,of_decide_eq_true (all_true tests i hi)⟩
  · intro i hi j hj r
    exact flip c.P (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj) r

end
end T31.Trial.Book
