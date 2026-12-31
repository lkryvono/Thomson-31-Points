module
public import T31.Borrow16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed
open Face (Interval Jet Branch Price)
noncomputable section

variable {f : Bool} {N D W V B b n T l : ℕ} {i j k : Branch}
  {p : Price} {w : Face.P16.Wt} {t : Face.P16.Tr} {a c e : ℕ}
  {r s u : ℝ}

structure Inherited (f : Bool) (N D W V B b n T l : ℕ) : Prop where
  head : header f N W n T = true
  mid : bank f W = true
  hv : vAll N V = true
  bx : borrow N B b = true
  parent : lossCheck f N D W B 8 = true
  lane : l<n
  mask : flag l (pass f (shared f N W V B n T) b)

theorem Inherited.tips (h : Inherited f N D W V B b n T l)
    (x : Line f N D W b (row T l) 0 i)
    (y : Line f N D W b (row T l) 1 j)
    (z : Line f N D W b (row T l) 2 k)
    (hr : x.I.tip r) (hs : y.I.tip s) (hu : z.I.tip u) :
    ∃ q : Face.P16.Vertex, q.Correct i j k r s u ∧
      q.Pays (wtAt W (row T l) 0) (wtAt W (row T l) 1) (wtAt W (row T l) 2)
        (target f (row T l)) (penalty B b) := by
  have g := h.bx
  simp only [borrow,Bool.and_eq_true,Nat.blt_eq] at g
  have xr := x.short (Interval.tip_mem hr)
  have ys := y.short (Interval.tip_mem hs)
  have zu := z.short (Interval.tip_mem hu)
  obtain ⟨rx,ex,rfl⟩ := x.pick hr
  obtain ⟨sy,ey,rfl⟩ := y.pick hs
  obtain ⟨uz,ez,rfl⟩ := z.pick hu
  have hv := (check_ix h.hv (end_lt ex) (end_lt ey) (end_lt ez)).2
  exact ⟨_,Fix.vx_sound (x.node rx ex) (y.node sy ey) (z.node uz ez) xr ys zu
      (x.transfer rx ex) (y.transfer sy ey) (z.transfer uz ez) hv,
    tips_pay h.head h.lane h.hv g.1.2 h.mask ex ey ez⟩

theorem Inherited.box (h : Inherited f N D W V B b n T l)
    (x : Line f N D W b (row T l) 0 i)
    (y : Line f N D W b (row T l) 1 j)
    (z : Line f N D W b (row T l) 2 k)
    (p0 : Line f N D W 8 (row T l) 0 i)
    (p1 : Line f N D W 8 (row T l) 1 j)
    (p2 : Line f N D W 8 (row T l) 2 k)
    (hr : r ∈ span N b 0) (hs : s ∈ span N b 1) (hu : u ∈ span N b 2)
    (ia : Face.P16.Fits i p w t a r) (jc : Face.P16.Fits j p w t c s)
    (ke : Face.P16.Fits k p w t e u) :
    Face.P16.Point p w t (target f (row T l)) a c e r s u := by
  obtain ⟨_,_,_,ax,ay,az,hl⟩ := reusable x y z p0 p1 p2 h.parent h.bx
  obtain ⟨hm,he,_⟩ := bank_sound h.mid
  have o := header_ok h.head
  apply (Face.P16.point_iff ..).mpr
  refine Face.P16.one_box (X:=x.I) (Y:=y.I) (Z:=z.I) hr hs hu ia jc ke hm he
    (closeWtAt o h.lane (by decide : 0<3) h.mid x.wt)
    (closeWtAt o h.lane (by decide : 1<3) h.mid y.wt)
    (closeWtAt o h.lane (by decide : 2<3) h.mid z.wt) ?_ ?_ ?_ ax ay az hl ?_
  · rw [x.weight ia]; exact Nat.cast_nonneg _
  · rw [y.weight jc]; exact Nat.cast_nonneg _
  · rw [z.weight ke]; exact Nat.cast_nonneg _
  · rw [x.weight ia,y.weight jc,z.weight ke]
    intro _ ar _ as' _ au
    exact h.tips x y z ar as' au
end
end T31.Lanes
