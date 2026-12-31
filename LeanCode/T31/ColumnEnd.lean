module
public import T31.ColumnCorner
public import T31.ColumnSize
public import T31.Single4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

def tagAt (g : QBGrid) (r : ℕ) := get 40 (read168 g.g.keys r) 0
def Atom (q : B4.Pack) (i j k v : ℕ) :=
  k ≤ 128*(q.r.d.k-1) ∧ node q.r.d (dir q.r.d i j) (coeff q.r.d (dir q.r.d i j))
    ((k-1)/128) (q.r.t.mesh k) v = true

theorem node_out {q : B4.Pack} {i j r u : ℕ} {a : Cert.Face} {x : B4.Extra}
    (pass : B4.part q i a x = true) (h : Found q.pg a.vp r j u) :
    Atom q i j (read168 (coordAt q.pg j) r) (nodeR a.vp u >>> 16) := by
  simp only [B4.part,Bool.and_eq_true] at pass
  have t := forall_ok pass.1.1.1.1.2 u h.1
  unfold checkNode at t
  rw [show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x))] at t
  have eq := h.2.1
  unfold hitN at eq
  rw [h.2.2] at eq
  rw [eq,← h.2.2]
  obtain ⟨l,m⟩ := Bool.and_eq_true_iff.mp t
  exact ⟨Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp l).2,m⟩

def CornerData (q : B4.Pack) (i h : ℕ) (f g : Cube) :=
  ∀ k, k<8 → ∀ r, r<q.pg.g.n → tagAt q.pg r = selectKey h k →
    cornerOf g k ≤ supportWord (read168 q.pg.g.keys r) ∧
    ∃ e : ℕ → TilePoint, cornerOf f k = quoteR q.r.d i e ∧
       (∀ j, j<3 → PointGeo q.pg j r (e j)) ∧
       ∀ j, j<3 → ∀ v, Atom q i j (read168 (coordAt q.pg j) r) v → PinNode v (e j)

theorem lowkey (x : ℕ) : get 40 (atN x 104 0) 0 = get 40 x 0 := by
  rw [get0,show atN x 104 0 = x % 2^104 from get0 ..,get0,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (show 40≤104 by decide))]

theorem corner_data {q : B4.Pack} {i h : ℕ} {a : Cert.Face} {x : B4.Extra} {f g : Cube}
    (sz : GeoColumns q.pg) (pass : B4.part q i a x = true) (d : CornerData q i h f g) :
    RoutedPrices a.tp h f g := by
  intro k hk r key
  have p := pass
  simp only [B4.part,Bool.and_eq_true] at p
  have ok := multi_pass sz p.1.1.2 key
  have u := ok.geom
  unfold laneKey at u
  have tag : tagAt q.pg r = selectKey h k := by
    unfold tagAt
    rw [← u,lowkey]
    exact key
  obtain ⟨s,e,y,t,b⟩ := d k hk r ok.range tag
  refine ⟨?_,s.trans_eq (share_support u).symm⟩
  rw [y]
  exact dot_upper ok t (fun j v hj a => b j hj _ (node_out pass a))

def Surface (q : B4.Pack) (Y : Config) :=
  ∀ (s : Span Y q.r.d), B4.start q = true → Box Y q.r.d →
    ∀ i, i<58 → ∀ f x, q.r.faces[i]? = some f → q.pages[i]? = some x →
      B4.part q i f x = true → ∀ j a b c, j<f.cp.nl → keyed f.tp j (rect a b c) →
        InRange (meshVal q.r.t) (xyz q Y i 0) a → InRange (meshVal q.r.t) (xyz q Y i 1) b →
        InRange (meshVal q.r.t) (xyz q Y i 2) c →
        skip f.tp j = false ∧ ∃ u v w : ℝ, inside u ∧ inside v ∧ inside w ∧
        ∃ F G : Cube, F u v w = (off:ℝ) - scale * T31.One.price (q:=q) s i ∧ 0 ≤ G u v w ∧
        Lines F u v w (curveFee f.tp j 0) (curveFee f.tp j 1) (curveFee f.tp j 2) (curveFee f.tp j 3) ∧
        Lines G u v w 0 0 0 (allow f.tp j) ∧ CornerData q i (rect a b c) F G

theorem surface_tests {q : B4.Pack} {Y : Config} (sz : GeoColumns q.pg) (h : Surface q Y) : FaceTests q Y := by
  intro s st box i hi f x hf hx p j a b c k v r t w
  obtain ⟨l,u,y,z,pu,py,pz,F,G,e,o,L,H,D⟩ := h s st box i hi f x hf hx p j a b c k v r t w
  exact ⟨l,u,y,z,pu,py,pz,F,G,e,o,L,H,corner_data sz p D⟩

end
end T31.One.Lane
