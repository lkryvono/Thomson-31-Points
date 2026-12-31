module
public import T31.Same16

@[expose] public section
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
namespace G16
noncomputable section
def Lanes.Grid.translate (g : Lanes.Grid) : T31.Lanes.Grid := ⟨g.size,g.ends⟩
def Lanes.Tile.translate (a : Lanes.Tile) : T31.Lanes.Tile := ⟨a.N,a.D,a.V,a.B⟩
def Axes.Segment.translate (s : Axes.Segment) : T31.Axes.Segment :=
  ⟨s.k,s.a.translate,s.b,s.j⟩
def Trial.Unit.translate (t : Trial.Unit) : T31.Trial.Unit :=
  ⟨t.a.translate,t.n,t.T,t.I,t.coord,t.seg,t.dest,t.split,t.reject⟩
def Trial.Tape.translate (d : Trial.Tape) : T31.Trial.Tape :=
  ⟨d.count,fun j => (d.atId j).translate,fun i => (d.pool i).translate,d.dim,d.g.translate,d.W,d.f⟩

theorem verdict_eq (f : Bool) (W : ℕ) (a : Lanes.Tile) (b n T : ℕ) :
    Lanes.verdict f W a b n T = T31.Lanes.verdict f W a.translate b n T := by
  rw [Lanes.verdict,pass_eq,shared_eq]
  rfl
theorem skip_eq (t : Lanes.Tile) (b : ℕ) :
    Lanes.skip t b = T31.Lanes.skip t.translate b := rfl
theorem boxes_eq (u : Trial.Unit) (p : ℕ → Bool) :
    u.onBoxes p = u.translate.onBoxes p := by
  simp only [Trial.Unit.onBoxes,skip_eq,every_eq]
  rfl

namespace Trial.Tape
variable (d : Trial.Tape)
theorem lookup_eq : d.lookup = d.translate.lookup := by
  funext i
  simp only [lookup,boxes_eq,every_eq]
  rfl
theorem above_eq : d.above = d.translate.above := by
  funext i
  simp only [above,every_eq]
  rfl
theorem labels_eq : d.labels = d.translate.labels := by
  funext i
  simp only [labels,label_eq,bank_eq]
  rfl
theorem geometry_eq : d.geometry = d.translate.geometry := by
  funext i
  simp only [geometry,Lanes.vAll,every_eq,Lanes.vCheck,check_eq]
  rfl
theorem charge_eq : d.charge = d.translate.charge := by
  funext mask i
  simp only [charge,Lanes.borrow,cost_eq,every_eq]
  rfl
theorem send_eq : d.send = d.translate.send := by
  funext i b
  simp only [send,Lanes.proper,every_eq,verdict_eq,Lanes.routeOK,gather_eq]
  rfl
theorem costs_eq : d.costs = d.translate.costs := by
  funext i
  simp only [costs,boxes_eq,send_eq]
  rfl
theorem target_eq (T a i j k : ℕ) :
    d.target T a i j k = (T31.Trial.Stock.mk d.g.translate d.W T).tagged d.f d.translate a i j k := rfl

theorem paid (s : T31.Axes.Source) (mask : ℕ → ℕ) (h : d.verify mask = true)
    (c : s.certified = true)
    (p : T31.Trial.All (d.translate.rail s) 0 d.dim) : d.translate.Paid s mask := by
  simp only [verify,every_eq,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨q,r⟩,v⟩,z⟩,m⟩,e⟩ := h
  rw [d.lookup_eq] at q
  rw [d.above_eq] at r
  rw [d.geometry_eq] at v
  rw [d.charge_eq] at z
  rw [d.labels_eq] at m
  rw [d.costs_eq] at e
  exact ⟨c,p,T31.Trial.Tape.all_iff.mpr q,T31.Trial.Tape.all_iff.mpr r,
    T31.Trial.Tape.all_iff.mpr v,T31.Trial.Tape.all_iff.mpr z,
    T31.Trial.Tape.all_iff.mpr m,T31.Trial.Tape.all_iff.mpr e⟩
end Trial.Tape

/-- Only the 1D catalogue and source are public. The geometry witnesses,
tree shape, loss masks and residual labels are existentially bound. -/
theorem Trial.Receipt.slab {g : Lanes.Grid} {W T dim i j k : ℕ} {f : Bool}
    {pool : ℕ → Axes.Segment} (h : Trial.Receipt g W T f pool dim i j k)
    (s : T31.Axes.Source) (c : s.certified = true)
    (p : T31.Trial.All (fun u => T31.Axes.Segment.ok s f g.translate W (pool u).translate) 0 dim) :
    (T31.Trial.Stock.mk g.translate W T).Slab s f i j k := by
  obtain ⟨n,d,m,id,ok,z⟩ := h
  let t := Trial.Tape.mk n d pool dim g W f
  change t.target T id i j k = true at z
  rw [t.target_eq] at z
  exact ⟨t.translate,m,id,t.paid s m ok c p,z⟩
end
end G16
