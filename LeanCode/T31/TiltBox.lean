module
public import T31.TiltBound
@[expose] public section
noncomputable section
namespace T31.Lanes.Tilt
open Speed Face G16.Red
set_option maxRecDepth 8192
def soundV (n l m V : ℕ) := ∀ {i j k : Branch} {r s t : ℝ} {X Y Z : ℕ},
    Fix.Node n i r → Fix.Node l j s → Fix.Node m k t →
    (Jet.dot.v r)^2 < 1 → (Jet.dot.v s)^2 < 1 → (Jet.dot.v t)^2 < 1 →
    Fix.amt X ≤ P16.S*i.tr.v r → Fix.amt Y ≤ P16.S*j.tr.v s → Fix.amt Z ≤ P16.S*k.tr.v t →
    (Fix.vertex V X Y Z).Correct i j k r s t
def points (N V : ℕ) := ∀ i<27, roomWord (pt V i) = true ∧
  soundV (pos N 0 (tier i)) (pos N 1 (mid i)) (pos N 2 (top i)) (pt V i)
theorem oldPoints {N V : ℕ} (h : vAll N V = true) : points N V := by
  intro i hi
  have t := all_true h i hi
  rw [vCheck,Bool.and_eq_true] at t
  exact ⟨t.1,fun x y z u v w a b c => Fix.vx_sound x y z u v w a b c t.2⟩
def badge (f : Bool) (N W V B n T a Q b : ℕ) :=
  if (at64 a 27).testBit b then result f (shared f N W V B n T) a Q b
  else pass f (shared f N W V B n T) b
def anchor (a Q b l j : ℕ) : ℝ :=
  if (at64 a 27).testBit b then (digit Q (key b j) l : ℝ) else 4
theorem midpoint (d : ℝ) (v : Bool) : P16.due d 4 v = d/8 := by
  cases v <;> simp [P16.due] <;> ring
variable {f : Bool} {N D W V B b n T l a Q : ℕ} {i j k : Branch}
theorem corners (head : header f N W n T = true) (hv : points N V) (hl : l<n)
    (bounds : bs B a b) (o : flag l (badge f N W V B n T a Q b))
    (x : Line f N D W b (row T l) 0 i)
    (y : Line f N D W b (row T l) 1 j)
    (z : Line f N D W b (row T l) 2 k)
    (u v w : Bool) :
    ∃ t : P16.Vertex, t.Correct i j k (P16.endpoint x.I u) (P16.endpoint y.I v) (P16.endpoint z.I w) ∧
      t.Pays (wtAt W (row T l) 0) (wtAt W (row T l) 1) (wtAt W (row T l) 2) (target f (row T l))
        (P16.due (terms a b 0) (anchor a Q b l 0) u + P16.due (terms a b 1) (anchor a Q b l 1) v +
         P16.due (terms a b 2) (anchor a Q b l 2) w) := by
  have ex := sideEnd b 0 u
  have ey := sideEnd b 1 v
  have ez := sideEnd b 2 w
  obtain ⟨hi,r,s,t⟩ := index (end_lt ex) (end_lt ey) (end_lt ez)
  obtain ⟨room,h⟩ := hv _ hi
  refine ⟨tip f N W (pt V (ix (side b 0 u) (side b 1 v) (side b 2 w))) (row T l) (ix (side b 0 u) (side b 1 v) (side b 2 w)),?_,?_⟩
  · have eqx : P16.endpoint x.I u = coord N 0 (side b 0 u) := by cases u <;> rfl
    have eqy : P16.endpoint y.I v = coord N 1 (side b 1 v) := by cases v <;> rfl
    have eqz : P16.endpoint z.I w = coord N 2 (side b 2 w) := by cases w <;> rfl
    have xr := x.short (P16.ep_mem x.I u)
    have ys := y.short (P16.ep_mem y.I v)
    have zt := z.short (P16.ep_mem z.I w)
    rw [eqx] at xr
    rw [eqy] at ys
    rw [eqz] at zt
    rw [r,s,t] at h
    rw [tip,r,s,t,eqx,eqy,eqz]
    exact h (x.node _ ex) (y.node _ ey) (z.node _ ez) xr ys zt
      (x.transfer _ ex) (y.transfer _ ey) (z.transfer _ ez)
  · unfold badge at o
    split at o
    · rename_i e
      simp only [anchor,e,↓reduceIte]
      exact pays head hl (fun m hm => (hv m hm).1) bounds.1 o u v w
    · rename_i e
      simp only [anchor,e,Bool.false_eq_true,↓reduceIte,midpoint]
      have g := ge_pays head hi hl room bounds.2.1 (corner_flag o ex ey ez)
      have div := Fix.div_hi (terms a b 0+(terms a b 1+terms a b 2)) (show (0:ℕ)<8 by decide)
      have ub : ((above (terms a b 0+(terms a b 1+terms a b 2)) 8 : ℕ):ℝ) ≤ penalty B b := by
        exact_mod_cast (Nat.le_succ _).trans bounds.2.2
      push_cast at div
      unfold P16.Vertex.Pays at *
      apply le_trans _ g
      apply mul_le_mul_of_nonneg_left _ P16.pos.le
      linarith only [div,ub]
end T31.Lanes.Tilt
namespace T31.Lanes.Tilt
open Speed Face Axes
set_option maxRecDepth 8192
theorem hit {c : Axes.Source} {f : Bool} {g : Grid} {W : ℕ} {a : Tile} {b n T U Q : ℕ} {cell : ℕ → ℕ}
    (v : c.certified = true) (h : c.checked f g W cell a b n T = true)
    (q : c.checked f g W cell a 8 n T = true)
    (z : bank f W = true) (j : points a.N a.V)
    (e : test (slab f a.N a.D W a.B 8) U 8)
    (u : useP a.N U b ∨ test (slab f a.N a.D W a.B b) U b) (bounds : bs a.B U b)
    (l : ℕ) (hl : l<n) (o : flag l (badge f a.N W a.V a.B n T U Q b)) {x y w : ℝ}
    (hx : x ∈ g.piece (cell 0)) (hy : y ∈ g.piece (cell 1)) (hw : w ∈ g.piece (cell 2))
    (p : contains a b x y w) : (c.schema f W).proves f (row T l) x y w := by
  obtain ⟨_,x0,p0,h0⟩ := Source.aligned v h q l hl 0 (by decide)
  obtain ⟨_,x1,p1,h1⟩ := Source.aligned v h q l hl 1 (by decide)
  obtain ⟨_,x2,p2,h2⟩ := Source.aligned v h q l hl 2 (by decide)
  rw [Source.checked,Bool.and_eq_true] at h
  obtain ⟨_,_,_,ax,ay,az,d0,d1,d2⟩ := getAxes e u x0 x1 x2 p0 p1 p2
  obtain ⟨hm,he,_⟩ := bank_sound z
  have H := header_ok h.1
  have ia := h0 x hx
  have jc := h1 y hy
  have ke := h2 w hw
  apply (P16.point_iff ..).mpr
  refine P16.tilted_box (X:=x0.I) (Y:=x1.I) (Z:=x2.I) (d:=fun j => (G16.Red.terms U b j:ℝ))
    (q:=anchor U Q b l) p.1 p.2.1 p.2.2 ia jc ke hm he
    (closeWtAt H hl (by decide : 0<3) z x0.wt)
    (closeWtAt H hl (by decide : 1<3) z x1.wt)
    (closeWtAt H hl (by decide : 2<3) z x2.wt) ?_ ?_ ?_ ax ay az d0 d1 d2 ?_
  · rw [x0.weight ia]; exact Nat.cast_nonneg _
  · rw [x1.weight jc]; exact Nat.cast_nonneg _
  · rw [x2.weight ke]; exact Nat.cast_nonneg _
  · rw [x0.weight ia,x1.weight jc,x2.weight ke]
    exact corners h.1 j hl bounds o x0 x1 x2
end T31.Lanes.Tilt
