module
public import T31.R6.Spans
public import T31.R6.Express

@[expose] public section
namespace T31.Rims
open Face CAP
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
structure UnitBox where
  i : ℕ
  j : ℕ
  k : ℕ
  d : ℕ
  u : ℕ
  loss : ℕ
  tips : ℕ
def Span.atEnd (b : Span) (s : Bool) := if s then b.j else b.i
def both (f : Bool → Bool) := f false && f true
theorem both_ok {f : Bool → Bool} (h : both f = true) (b) : f b = true := by
  rw [both,Bool.and_eq_true] at h;cases b; exact h.1;exact h.2
namespace Bank
variable (B : Bank) (D : Plan)
def block (t : UnitBox) : Fix.Slab :=
  ⟨B.slab (B.b t.i),B.slab (B.b t.j),B.slab (B.b t.k),t.d,t.u,D.mid,D.dev,t.loss⟩
def link (i j k v l : ℕ) :=
  let e := B.t v
  Nat.blt v B.nt && Nat.beq i e.i && Nat.beq j e.j && Nat.beq k e.k && Nat.ble l e.loss
def pay (t : UnitBox) :=
  ((Nat.blt t.i B.nb && Nat.blt t.j B.nb && Nat.blt t.k B.nb) &&
  (B.block D t).geometry) &&
  both fun x => both fun y => both fun z =>
   B.link ((B.b t.i).atEnd x) ((B.b t.j).atEnd y) ((B.b t.k).atEnd z)
     (slot 14 t.tips ((if x then 1 else 0)+(if y then 2 else 0)+(if z then 4 else 0))) t.loss
noncomputable section
variable {B D} {s : Spec} {i j k v l : ℕ} {a b c : Branch}
theorem Sound.endpt {b : Span} (q : B.Sound D b)
    (h : D.Ready) (hs : s.Valid D.p) {x : ℝ} (t : q.I.tip x) :
    ∃ e, Fast.Fits D.p (B.a (b.atEnd e)).pt s (D.axis s (B.zone b)) ∧
      x = Fast.atX (B.a (b.atEnd e)).pt := by
  rcases t with t|t
  · exact ⟨false,Atom.accurate h hs q.lo,t.trans Atom.row_eq⟩
  · refine ⟨true,?_,t.trans (Atom.row_eq (a:=B.right b))⟩
    rw [q.same];exact Atom.accurate h hs q.hi

attribute [local irreducible] Fast.check Rates.line
theorem Valid.pays (p : B.Valid D) (h : D.Ready) (hs : s.Valid D.p)
    (x : Fast.Fits D.p (B.a i).pt s a) (y : Fast.Fits D.p (B.a j).pt s.next b)
    (z : Fast.Fits D.p (B.a k).pt s.next.next c)
    (r : B.link i j k v l = true) :
    ∃ q : P16.Vertex, q.Correct a b c (Fast.atX (B.a i).pt) (Fast.atX (B.a j).pt)
      (Fast.atX (B.a k).pt) ∧ q.Pays (D.p.book.W s.l) (D.p.book.W s.m)
        (D.p.book.W s.n) (s.fee D.p) l := by
  simp only [link,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq] at r
  obtain ⟨⟨⟨⟨hv,rfl⟩,rfl⟩,rfl⟩,hle⟩ := r
  have ok := p.tip v (by omega) hv
  rw [point,probe,Bool.and_eq_true] at ok
  obtain ⟨q,hq,pay⟩ := Fast.verified h.labels hs h.cache x y z ok.2
  exact ⟨q,hq,(mul_le_mul_of_nonneg_left (add_le_add_right (Nat.cast_le.mpr hle) _) P16.pos.le).trans pay⟩

theorem Valid.solid (p : B.Valid D) (h : D.Ready) {t : UnitBox} (ok : B.pay D t = true)
    {r u v : ℝ}
    (hr : r ∈ Set.Icc (dec (B.x (B.b t.i))) (dec (B.y (B.b t.i))))
    (hu : u ∈ Set.Icc (dec (B.x (B.b t.j))) (dec (B.y (B.b t.j))))
    (hv : v ∈ Set.Icc (dec (B.x (B.b t.k))) (dec (B.y (B.b t.k))))
    (ra : Coeff.applies (B.zone (B.b t.i)) r)
    (ua : Coeff.applies (B.zone (B.b t.j)) u)
    (va : Coeff.applies (B.zone (B.b t.k)) v) : D.goal r u v := by
  simp only [pay,Bool.and_eq_true,Nat.blt_eq] at ok
  obtain ⟨⟨⟨⟨i,j⟩,k⟩,g⟩,t8⟩ := ok
  have a := p.good i
  have b := p.good j
  have c := p.good k
  intro s hs
  obtain ⟨ax,ay,az,hl⟩ := (B.block D t).geom_sound (a.bound h hs) (b.bound h hs.rot)
    (c.bound h hs.rot.rot) g
  refine Plan.box h (X:=a.I) (Y:=b.I) (Z:=c.I) hr hu hv ra ua va hs ax ay az hl ?_
  intro x hx y hy z hz
  obtain ⟨d,fx,rfl⟩ := a.endpt h hs hx
  obtain ⟨e,fy,rfl⟩ := b.endpt h hs.rot hy
  obtain ⟨f,fz,rfl⟩ := c.endpt h hs.rot.rot hz
  exact p.pays h hs fx fy fz (both_ok (both_ok (both_ok t8 d) e) f)
end
end Bank
end T31.Rims
