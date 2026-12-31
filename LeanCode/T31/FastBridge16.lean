module
public import T31.Bridge16
public import T31.Memo16
public import T31.Wheels16
public import T31.WireFees16

@[expose] public section
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
namespace G16
noncomputable section

open Lanes
theorem mark_eq : Scatter.mark = T31.Lanes.Scatter.mark := by
  funext n b s p I R m
  induction m with
  | zero => rfl
  | succ k ih => rw [Scatter.mark,T31.Lanes.Scatter.mark,ih];rfl

theorem part_eq : Scatter.part = T31.Lanes.Scatter.part := by
  funext n T I R m
  simp only [Scatter.part,mark_eq]
  rfl

theorem fast_eq : Scatter.packed = T31.Lanes.Scatter.packed := by
  funext n T d I R m
  induction d generalizing I R m with
  | zero => exact congrFun (congrFun (congrFun (congrFun (congrFun part_eq n) T) I) R) m
  | succ d ih =>
    rw [Scatter.packed,T31.Lanes.Scatter.packed]
    simp only [part_eq,ih]
    rfl

def Lanes.CornerKey.translate (k : CornerKey) : T31.Lanes.CornerKey := ⟨k.x,k.y,k.z,k.v⟩
def Trial.Points.translate (p : Trial.Points) : T31.Trial.Points :=
  ⟨⟨p.cache.size,fun i => (p.cache.point i).translate⟩,p.pointers⟩
theorem Trial.Points.check_eq (p : Trial.Points) : p.check = p.translate.check := by
  funext i
  simp only [check,CornerKey.ok,G16.check_eq]
  rfl
theorem Trial.Points.refs_eq (p : Trial.Points) (d : Trial.Tape) :
    p.refs d = p.translate.refs d.translate := by
  funext i
  simp only [refs,PointCache.uses,every_eq]
  rfl

namespace Trial.Tape
variable (d : Trial.Tape)
theorem remit_eq : d.remit = d.translate.remit := by
  funext i b
  simp only [remit,Lanes.proper,every_eq,verdict_eq,compare,fast_eq]
  rfl
theorem bills_eq : d.bills = d.translate.bills := by
  funext i
  simp only [bills,boxes_eq,remit_eq]
  rfl

theorem paid_fast (s : T31.Axes.Source) (mask : ℕ → ℕ) (p : Points)
    (h : d.verifyFast mask p = true)
    (c : s.certified = true)
    (l : T31.Trial.All (d.translate.rail s) 0 d.dim) : d.translate.Paid s mask := by
  simp only [verifyFast,every_eq,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨q,r⟩,z⟩,m⟩,e⟩,v⟩,w⟩ := h
  rw [d.lookup_eq] at q
  rw [d.above_eq] at r
  rw [d.charge_eq] at z
  rw [d.labels_eq] at m
  rw [d.bills_eq] at e
  rw [p.check_eq] at v
  rw [p.refs_eq] at w
  exact ⟨c,l,T31.Trial.Tape.all_iff.mpr q,T31.Trial.Tape.all_iff.mpr r,
    p.translate.geometry d.translate (T31.Trial.Tape.all_iff.mpr v) (T31.Trial.Tape.all_iff.mpr w),
    T31.Trial.Tape.all_iff.mpr z,T31.Trial.Tape.all_iff.mpr m,
    d.translate.bills_ok (T31.Trial.Tape.all_iff.mpr e)⟩
end Trial.Tape

theorem Trial.Fast.slab {g : Lanes.Grid} {W T dim i j k : ℕ} {f : Bool}
    {pool : ℕ → Axes.Segment} (h : Trial.Fast g W T f pool dim i j k)
    (s : T31.Axes.Source) (c : s.certified = true)
    (p : T31.Trial.All (fun u => T31.Axes.Segment.ok s f g.translate W (pool u).translate) 0 dim) :
    (T31.Trial.Stock.mk g.translate W T).Slab s f i j k := by
  obtain ⟨n,d,m,r,id,ok,z⟩ := h
  let t := Trial.Tape.mk n d pool dim g W f
  change t.target T id i j k = true at z
  rw [t.target_eq] at z
  exact ⟨t.translate,m,id,t.paid_fast s m r ok c p,z⟩
end
end G16
