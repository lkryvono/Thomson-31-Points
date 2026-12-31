module
public import T31.ColumnNode
public import T31.ColumnBill

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

def oneAng (g : QBGrid) (d : Data) (i j r : ℕ) :=
  read168 (Cert.branch g.g.h0 g.g.h1 g.g.h2 j) r*weight d i j

theorem upper_hit {g : QBGrid} {v : VP} {r j u : ℕ} (d : Data) (i : ℕ) {x : TilePoint}
    (h : Found g v r j u) (a : PointGeo g j r x) (t : PinNode (nodeR v u >>> 16) x) :
    (ctr:ℝ)*scale - scale^2*x.cost (weight d i j) + ↑(oneAng g d i j r) ≤ (costN g (nodeR v u) r:ℝ) := by
  unfold costN
  rw [h.2.2]
  exact upper_point _ a t

def quoteR (d : Data) (i : ℕ) (e : ℕ → TilePoint) :=
  (off:ℝ) - scale * ((e 0).cost (weight d i 0) + (e 1).cost (weight d i 1) + (e 2).cost (weight d i 2))

theorem dot_compare {u v w a b c x : ℕ} {m n o : ℝ}
    (ok : u+v+w+(off-3*ctr)*unit ≤ x*unit + (a+b+c))
    (h : (ctr:ℝ)*scale - scale^2*m + ↑a ≤ u)
    (k : (ctr:ℝ)*scale - scale^2*n + ↑b ≤ v)
    (l : (ctr:ℝ)*scale - scale^2*o + ↑c ≤ w) :
    (off:ℝ) - scale*(m+n+o) ≤ x := by
  have t := (Nat.cast_le (α:=ℝ)).mpr ok
  simp only [Nat.cast_add,Nat.cast_mul,unit_cast,Nat.cast_sub (show 3*ctr≤off by decide),
    Nat.cast_ofNat] at t
  apply le_of_mul_le_mul_right _ scale_pos
  linarith only [t,h,k,l]

theorem dot_upper {g : QBGrid} {v : VP} {r i x : ℕ} {d : Data} {e : ℕ → TilePoint}
    (ok : PriceDot g v x d i r)
    (a : ∀ j, j<3 → PointGeo g j r (e j))
    (t : ∀ j u, j<3 → Found g v r j u → PinNode (nodeR v u >>> 16) (e j)) :
    quoteR d i e ≤ priceWord (get 168 x r) := by
  obtain ⟨l,m,n,s,y,z,k⟩ := price_rows ok
  have A := upper_hit d i s (a 0 (by decide)) (t 0 _ (by decide) s)
  have B := upper_hit d i y (a 1 (by decide)) (t 1 _ (by decide) y)
  have C := upper_hit d i z (a 2 (by decide)) (t 2 _ (by decide) z)
  have t0 : oneAng g d i 0 r = read168 g.g.h0 r * weight d i 0 := rfl
  have t1 : oneAng g d i 1 r = read168 g.g.h1 r * weight d i 1 := rfl
  have t2 : oneAng g d i 2 r = read168 g.g.h2 r * weight d i 2 := rfl
  rw [t0] at A
  rw [t1] at B
  rw [t2] at C
  exact dot_compare (x:=lanePrice x r) k A B C

theorem share_support {x y : ℕ} (a : atN x 104 0 = y) :
    supportWord x = supportWord y := by
  unfold supportWord
  suffices z : get 64 (x >>> 40) 0 = get 64 (y >>> 40) 0 by rw [get,get] at z;rw [z]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [get_bit,get_bit,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  subst y
  change _ = (_ && (get 104 x 0).testBit _)
  rw [get_bit]
  by_cases h : k<64
  · simp [h,show 40+k<104 by omega]
  simp [h]

end
end T31.One.Lane
