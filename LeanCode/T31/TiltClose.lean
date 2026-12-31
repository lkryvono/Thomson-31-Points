module
public import T31.TiltStock
@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace T31.Trial
open Lanes Axes
open Face Face.P16 Face.Jet
noncomputable section
variable {c : Axes.Source}
theorem Stock.raw_ok (a : Trial.Stock)
    (z : a.Proven c false) :
    Search.P.RawOK (valid (c.outer.c c.L).price (wage a.W) (fee c.P)) (prices false a.T) := by
  apply raw_sorted
  intro i j k ij jk hk r u v d
  obtain ⟨hl,x,y,b⟩ := key_all (a.has_keys z) (i:=i) (j:=j) (k:=k) ⟨ij,jk,hk⟩
  let l := readRow false a.T i j k
  have g : Point (c.outer.c c.L).price (wage a.W) (fee c.P) (target false l) (lab false l 0) (lab false l 1) (lab false l 2) r u v :=
    a.all z d _ hl
  change lab false l 0 = i at x
  change lab false l 1 = j at y
  change lab false l 2 = k at b
  rw [x,y,b] at g
  exact (point_iff ..).mp g

theorem Stock.fold_ordered (a : Trial.Stock)
    (z : a.Proven c true)
    (i j k : ℕ) (ij : i≤j) (jk : j≤k) (hk : k<36) :
    foldValid (c.outer.c c.L).price (wage a.W) (fee c.P) i j k (target true (readRow true a.T i j k)) := by
  intro r u v d
  obtain ⟨hl,x,y,b⟩ := key_all (a.has_keys z) (i:=i) (j:=j) (k:=k) ⟨ij,jk,hk⟩
  have g := a.all z d _ hl
  change (folded (c.outer.c c.L).price (wage a.W) (fee c.P)).proves true
    (row a.T _) r u v at g
  have low := fun {j : ℕ} (hj : j<3) => foldLow (a.has_keys z) hl hj
  unfold Scheme.proves Point at g
  rw [foldBridge (by decide : 0<3) (low (by decide)),foldBridge (by decide : 1<3) (low (by decide)),
    foldBridge (by decide : 2<3) (low (by decide))] at g
  unfold readRow at x y b
  rw [x,y,b] at g
  exact g

theorem Stock.fold_ok (a : Trial.Stock)
    (z : a.Proven c true) :
    ∀ i j k, i<36 → j<36 → k<36 → foldValid (c.outer.c c.L).price (wage a.W) (fee c.P) i j k (prices true a.T i j k) := by
  intro i j k hi hj hk
  have e := a.fold_ordered z
  unfold prices Face.P16.normalize
  split
  · split
    · exact e i j k (by omega) (by omega) hk
    · split
      · exact (e i k j (by omega) (by omega) hj).rot.swap.rot.rot
      · exact (e k i j (by omega) (by omega) hj).rot
  · split
    · exact (e j i k (by omega) (by omega) hk).swap
    · split
      · exact (e j k i (by omega) (by omega) hi).rot.rot
      · exact (e k j i (by omega) (by omega) hi).rot.swap
end
end T31.Trial
namespace T31.Trial.Stock
open Rims Outer Face Lanes Axes
noncomputable section
variable (p : Trial.Stock) (c : Axes.Source) (B : Labels.Vec) (b : ℤ)
def table : Labels.Rates := ⟨b,wage p.W,B,prices false p.T⟩
def ready (l u : Partition) :=
  (c.health && c.outer.baseline (b+3855308390000) && c.limits B l u) = true ∧ p.Proven (c.signed 4) false

theorem table_ok {l u : Partition} (h : p.ready c B b l u) :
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
    simp only [Trial.Stock.table,P16.score,P16.corner,four_eq c.P (Nat.mod_lt i (by decide : 0<9)),
      four_eq c.P (Nat.mod_lt j (by decide : 0<9)),four_eq c.P (Nat.mod_lt k (by decide : 0<9))]
    exact p.raw_ok z i j k hi hj hk r t v d

def foldReady (Q : ℕ → ℤ) :=
  (c.health && c.outer.baseline (58*b+3855308380640) &&
  every (fun i => decide (10000000000*Q i ≤ -2*FP.πup*wage p.W i)) 6) = true ∧
    p.Proven (c.signed 5) true

theorem fold_valid {Q : ℕ → ℤ} (h : p.foldReady c b Q) :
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
end T31.Trial.Stock
open T31 T31.Lanes T31.Axes T31.Rims T31.Labels
noncomputable section
namespace T31.CalA
variable (z : ℕ → ℕ) (p : ℕ → ℕ → Axes.Partition)
theorem soundT (d : Trial.Stock) {Q : ℕ → ℤ}
    (angles : Lanes.every (fun i => decide (10000000000*Q i ≤ -2*FP.πup*wage d.W i)) 6 = true)
    (ok : d.Proven ((source z p).signed 5) true) :
    (FP.Fold.mk (tab.c (source z p).L).price (wage d.W) (fee (signs data 5))
      (prices true d.T) (-857493424) Q).Valid := by
  apply d.fold_valid (source z p) (-857493424)
  simp only [Trial.Stock.foldReady,Bool.and_eq_true]
  exact ⟨⟨⟨health z p,base⟩,angles⟩,ok⟩
theorem linkedT (z : ℕ → ℕ) (p : ℕ → ℕ → Axes.Partition) (d : Trial.Stock)
    (w : d.W = FWage) (t : d.T = FPrice)
    (ok : d.Proven ((source z p).signed 5) true) :
    (Fold31.scheme (tab.c (source z p).L).price (fee (signs data 5))).Valid := by
  have wages : Lanes.every (fun i => decide (10000000000*Fold31.q i ≤ -2*FP.πup*wage d.W i)) 6 = true := by
    rw [w]
    exact Fold31.wages
  have ans := soundT z p d wages ok
  rw [w,t] at ans
  exact ans
end T31.CalA
namespace T31.CalB
variable (z : ℕ → ℕ) (p : ℕ → ℕ → Axes.Partition)
theorem soundT (d : Trial.Stock) (w : d.W = X2BW) (t : d.T = X2BT)
    (ok : d.Proven ((source z p).signed 4) false) :
    TableOK edge1 (tab.c (source z p).L).price (four data) := by
  have ready : d.ready (source z p) edge1.B edge1.base low high := by
    simp only [Trial.Stock.ready,Bool.and_eq_true]
    exact ⟨⟨⟨health z p,base⟩,bounds z p⟩,ok⟩
  have q := d.table_ok (source z p) edge1.B edge1.base ready
  unfold Trial.Stock.table at q
  rw [w,t] at q
  exact Labels.Bind.prices_B q
end T31.CalB
namespace T31.CalC
variable (z : ℕ → ℕ) (p : ℕ → ℕ → Axes.Partition)
theorem soundT (d : Trial.Stock) (w : d.W = X2CW) (t : d.T = X2CT)
    (ok : d.Proven ((source z p).signed 4) false) :
    TableOK nearA (tab.c (source z p).L).price (four data) := by
  have ready : d.ready (source z p) nearA.B nearA.base low high := by
    simp only [Trial.Stock.ready,Bool.and_eq_true]
    exact ⟨⟨⟨health z p,base⟩,bounds z p⟩,ok⟩
  have q := d.table_ok (source z p) nearA.B nearA.base ready
  unfold Trial.Stock.table at q
  rw [w,t] at q
  exact Labels.Bind.prices_C q
end T31.CalC
namespace T31
open Trial Lanes Labels Axes
variable (g : Grid) (z : ℕ → ℕ) (p : ℕ → ℕ → Axes.Partition)
theorem CalA.closeT (h : (Stock.mk g FWage FPrice).Proven ((CalA.source z p).signed 5) true) :
    ∃ r t, (Fold31.scheme r t).Valid := by
  exact ⟨_,_,CalA.linkedT z p _ rfl rfl h⟩

theorem CalB.closeT (h : (Stock.mk g X2BW X2BT).Proven ((CalB.source z p).signed 4) false) :
    ∃ r t, TableOK edge1 r t := by
  exact ⟨_,_,CalB.soundT z p _ rfl rfl h⟩

theorem CalC.closeT (h : (Stock.mk g X2CW X2CT).Proven ((CalC.source z p).signed 4) false) :
    ∃ r t, TableOK nearA r t := by
  exact ⟨_,_,CalC.soundT z p _ rfl rfl h⟩
end T31
