module
public import T31.NodeBoost10
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def κ10 (d : Data) (l I : ℕ) := (at9 d l I 0)^2

def DigSide.data (X : DigSide) (long : Bool) (x : Node10.Side) (σ κ : ℝ) :=
  if long then X.read x σ κ else X.readA σ κ

def AxisSpec10 (d : Data) (f a : ℕ) (odd long : Bool) (σ : ℝ) (A C D E : ℕ)
    (get : ℕ → Node10.Side) : Rule1 := fun l I recId =>
  ∃ X : DigSide, EncSide (get recId) A C D E X ∧ SideCap10 (get recId) X ∧
  ∀ i, i<8 → 8*I+i < 22*2^l → (axis d l I i).Valid →
    ∀ x, (axis d l I i).inside x →
      (X.data long (get recId) σ (κ10 d l I)).Valid (fee10 d f a odd x) i ((axis d l I i).frac x) x

structure GeomCell10 (g : Node10.Geo) (G : DigGeo) (X Y Z : Segment)
    (i j k : ℕ) (u v w : ℝ) : Prop where
  vx : X.Valid
  vy : Y.Valid
  vz : Z.Valid
  g0 : ∀ x y z, X.inside x → Y.inside y → Z.inside z →
    (G.first g).Valid u i j k (X.frac x) (Y.frac y) (Z.frac z) x y z
  g1 : ∀ x y z, X.inside x → Y.inside y → Z.inside z →
    (G.second g).Valid v j k i (Y.frac y) (Z.frac z) (X.frac x) y z x
  g2 : ∀ x y z, X.inside x → Y.inside y → Z.inside z →
    (G.third g).Valid w k i j (Z.frac z) (X.frac x) (Y.frac y) z x y
  ang : ∀ x y z, X.inside x → Y.inside y → Z.inside z →
    G.angles.Valid i j k (X.frac x) (Y.frac y) (Z.frac z) x y z

def GeoSpec10 (d : Data) : Rule3 := fun r g ok z =>
  AxisBits d r z Dead ∧ ∃ G : DigGeo, EncGeo g G ∧ GeoCap10 g G ∧
    AtMask ok fun i j k =>
      8*r.x+i < 22*2^r.l ∧ 8*r.y+j < 22*2^r.l ∧ 8*r.z+k < 22*2^r.l ∧
      GeomCell10 g G (axis d r.l r.x i) (axis d r.l r.y j) (axis d r.l r.z k)
        i j k (κ10 d r.l r.x) (κ10 d r.l r.y) (κ10 d r.l r.z)

structure Plan10 where
  (f a b c : ℕ)
  (odd long : Bool)
  (face : Node10.Face)
  (x y z : Node10.Way)
  (σ τ ρ : ℝ)

namespace Plan10
variable (p : Plan10) (d : Data) (T : ℝ)

def F := price10 d p.f p.a p.b p.c p.odd
def route : Way10 :=
  ⟨p.long,p.face,p.x,p.y,p.z,GeoSpec10 d,
    AxisSpec10 d p.f p.a p.odd p.long p.σ 9 9 9 81 (fun n => Node10.get0 n p.x),
    AxisSpec10 d p.f p.b p.odd p.long p.τ 1 9 1 9 (fun n => Node10.get1 n p.y),
    AxisSpec10 d p.f p.c p.odd p.long p.ρ 1 1 1 1 (fun n => Node10.get2 n p.z)⟩
structure Valid : Prop where
  caps : FCap10 p.face
  rates : rateBool10 p.face (weight d p.f p.a) (weight d p.f p.b) (weight d p.f p.c) = true
  goal : T+6-(p.σ+p.τ+p.ρ) ≤ fp56 p.face.goal

def params (r : Addr) : Shifts10 :=
  ⟨p.σ,p.τ,p.ρ,κ10 d r.l r.x,κ10 d r.l r.y,κ10 d r.l r.z⟩

def menu (long : Bool) (b : Raw10) (w : Shifts10) : Trio10 :=
  ⟨b.X.data long b.x w.s0 w.k0,b.Y.data long b.y w.s1 w.k1,b.Z.data long b.z w.s2 w.k2,
    b.G.first b.g,b.G.second b.g,b.G.third b.g,rate10 b.f,b.G.angles⟩

theorem switch10 {b : Raw10} {s : Shifts10} {l : Bool} {x y : ℕ}
    (a : Room10 x ∧ LaneOK10 (b.trio s) x b.f) (c : Room10 y ∧ LaneOK10 (b.trioA s) y b.f) :
    Room10 (cond l x y) ∧ LaneOK10 (menu l b s) (cond l x y) b.f := by
  cases l
  · exact c
  exact a

theorem menu_ok (long : Bool) (b : Raw10) (w : Shifts10) (e : b.Enc) (h : b.Capped) :
    let s := Node10.side3 long b.f b.g b.x b.y b.z
    Room10 s ∧ LaneOK10 (menu long b w) s b.f := by
  unfold Node10.side3
  exact switch10 ⟨room10_long e h,b.lane10 w e h.all.1 h.all.2.1⟩
    ⟨room10_short e h,b.lane10A w e h.all.2.2.1 h.all.2.2.2⟩

theorem fields {l : Bool} {b : Raw10} {w : Shifts10} :
    let t := menu l b w
    t.s0.κ = w.k0 ∧ t.s1.κ = w.k1 ∧ t.s2.κ = w.k2 ∧
      t.s0.σ+t.s1.σ+t.s2.σ = w.s0+w.s1+w.s2 := by
  cases l <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem joint (v : p.Valid d T) {r : Addr} {g ok z x y w}
    (P : (p.route d).P r g ok z) (X : (p.route d).X r.l r.x x) (Y : (p.route d).Y r.l r.y y)
    (Z : (p.route d).Z r.l r.z w) :
    let s := (p.route d).amount g x y w
    Room10 s ∧ AtMask ok (Paid10 d (p.F d) T r s) ∧ AxisBits d r z Dead := by
  obtain ⟨dead,G,eg,cg,hg⟩ := P
  obtain ⟨A,ex,cx,hx⟩ := X
  obtain ⟨B,ey,cy,hy⟩ := Y
  obtain ⟨C,ez,cz,hz⟩ := Z
  let b : Raw10 := ⟨p.face,g,Node10.get0 x p.x,Node10.get1 y p.y,Node10.get2 w p.z,G,A,B,C⟩
  let t := menu p.long b (p.params d r)
  obtain ⟨room,lane⟩ := menu_ok p.long b (p.params d r) ⟨ex,ey,ez,eg⟩ ⟨cx,cy,cz,cg,v.caps⟩
  refine ⟨room,?_,dead⟩
  intro i j k hi hj hk m
  obtain ⟨u,v',l,h⟩ := hg i j k hi hj hk m
  obtain ⟨j0,j1,j2,js⟩ := fields (l:=p.long) (b:=b) (w:=p.params d r)
  have E : t.SortedCell d p.f p.a p.b p.c p.odd (axis d r.l r.x i) (axis d r.l r.y j)
      (axis d r.l r.z k) i j k :=
    by
      refine ⟨h.vx,h.vy,h.vz,hx i hi u h.vx,hy j hj v' h.vy,hz k hk l h.vz,?_,?_,?_,h.ang⟩
      · rw [j0];exact h.g0
      · rw [j1];exact h.g1
      rw [j2];exact h.g2
  refine paid_sorted E (rate10_bound v.rates) ?_
  intro a c e ha hc he
  have R : fp56 p.face.goal + balance10 ((p.route d).amount g x y w) a c e ≤ t.value a c e :=
    lane a c e (by omega) (by omega) (by omega)
  rw [js]
  change T + balance10 ((p.route d).amount g x y w) a c e + 6 - (p.σ+p.τ+p.ρ) ≤ t.value a c e
  linarith only [v.goal,R]

theorem ready (v : p.Valid d T) : (p.route d).Ready d (p.F d) T :=
  fun _ _ _ _ _ _ _ h x y z => (p.joint d T v h x y z).2

theorem run_ok (v : p.Valid d T) {r : Addr} {t x y z m}
    (h : Checked3 (GeoSpec10 d) r t)
    (a : Checked1 (p.route d).X r.l r.x x) (b : Checked1 (p.route d).Y r.l r.y y)
    (c : Checked1 (p.route d).Z r.l r.z z)
    (e : (p.route d).run t x y z m = true) : Safe d (p.F d) T r m :=
  walk10 (p.ready d T v) h a b c e

end Plan10
end
end T31.Node
