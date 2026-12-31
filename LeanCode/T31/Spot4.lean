module
public import T31.Gate4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

open Form
def spot (a : Fees ℝ) (r u v : ℝ) : TilePoint :=
  {point a r u v with halfW := 2*a.halfW, cosE := cosE r u v/2}
theorem spot_eq (a : Fees ℝ) (r u v : ℝ) (w : ℕ) :
    (spot a r u v).cost w = (point a r u v).cost w := by
  simp only [spot,point,TilePoint.cost]
  ring

def QuadSpot (t : Tables) (g : QBGrid) (r j k u v : ℕ) :=
  read168 (coordAt g j) r = k ∧ ∀ a : Fees ℝ, PointGeo g j r
    (spot a (meshVal t k) (meshVal t u) (meshVal t v))

def SpotGeo (t : Tables) (g : QBGrid) :=
  ∀ r, r<g.g.n → ∀ x y z, x<4096 → y<4096 → z<4096 →
     tagAt g r = 2^36+x+y*2^12+z*2^24 →
     scale * slack (meshVal t x) (meshVal t y) (meshVal t z) ≤ supportWord (read168 g.g.keys r) ∧
     QuadSpot t g r 0 x y z ∧ QuadSpot t g r 1 y z x ∧ QuadSpot t g r 2 z x y

def EdgeFees (q : B4.Pack) :=
  ∀ i, i<58 → ∀ j, j<3 → ∀ k v, Atom q i j k v →
    ∀ x y, PinNode v (spot (fees q.r.d (dir q.r.d i j) (meshVal q.r.t k)) (meshVal q.r.t k) x y)

def endAt (a t : ℕ) := atN a 12 (t%2)
theorem end_ok (a t : ℕ) : endAt a t < 4096 := by
  rw [endAt,fetch];exact Nat.mod_lt _ (by decide)
theorem end_key {a b c k : ℕ} (u : Ordered a) (v : Ordered b) (w : Ordered c) (hk : k<8) :
    selectKey (rect a b c) k = 2^36+endAt a k+endAt b (k/2)*2^12+endAt c (k/4)*2^24 := by
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := rectangle u v w
  interval_cases k <;> norm_num [selectKey,endAt,e0,e1,e2,e3,e4,e5]
theorem end_mix (q : B4.Pack) (a t : ℕ) :
    mixR (↑(t%2):ℝ) (lowerAt q a) (upperAt q a) = meshVal q.r.t (endAt a t) := by
  rcases Nat.mod_two_eq_zero_or_one t with e|e <;> simp [e,endAt,mixR,lowerAt,upperAt]

end
end T31.One.Lane
