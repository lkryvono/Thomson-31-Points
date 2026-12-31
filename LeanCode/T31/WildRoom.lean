module
public import T31.WildLine

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild.Settle
open CaseGeometry Face P16 Finset Rims Lanes FP
noncomputable section
variable {Y : Config} {A : Faceted Y} {f : Fold}
abbrev Person := Hull27.Label
variable {L : Person → ℕ} {i j k : Person} {x y z : ℕ} {d : ℤ}

def room (A : Faceted Y) (f : Fold) (L : Person → ℕ) (s : Finset Person) : ℝ :=
  S*f.p.tileValue A s + Rims.charge A (f.incline A L) s + f.add -
    Rims.charge A (fun i _ => B (L i)) s

def send (Y : Config) (f : Fold) (a b : ℕ) (j k : Person) : ℝ :=
  f.T (b+5-a) (chord Y j k)

theorem atSide (g : Ready31 A) (f : Fold) (hx : x<6) (t : A.atlas.Tri j i k) :
    foldSide f.p f.W f.T (6*L i + x) (chord Y j k) (chord Y k i) (chord Y i j) =
    S*f.p.part (chord Y j k) (chord Y k i) (chord Y i j) + f.incline A L i j +
      send Y f (L i) x j k := by
  have e := Labels.ang_at g.geo.admiss i j k
  unfold Labels.ang at e
  unfold foldSide Fold.incline Words.tilt send
  rw [show (6*L i+x)/6=L i by omega,show (6*L i+x)%6=x by omega,e,t.a.next]

theorem atTri (g : Ready31 A) (b : Bounds31 Y)
    (t : A.atlas.Tri j i k) (s : {i,j,k} ∈ A.tiles)
    (hx : x<6) (hy : y<6) (hz : z<6)
    (pay : Bought f (6*L i+x) (6*L j+y) (6*L k+z) d) :
    (d:ℝ) ≤ room A f L {i,j,k} +
      (send Y f (L i) x j k + send Y f (L j) y k i + send Y f (L k) z i j) := by
  have u := pay _ _ _ (Labels.tile_domain g.geo b s)
  rw [atSide g f hx t,atSide g f hy t.rot.rot,atSide g f hz t.rot,
    show (6*L i+x)/6=L i by omega,show (6*L j+y)/6=L j by omega,
    show (6*L k+z)/6=L k by omega] at u
  rw [room,Labels.physical_F f.p s,Price.F,at_charge g _ t s,at_charge g _ t s]
  push_cast at u
  linarith only [u]

theorem sendComm (Y : Config) (f : Fold) (a b : ℕ) (j k : Person) :
    send Y f a b j k = send Y f a b k j := by unfold send;rw [Labels.rev Y j k]

theorem atTile (g : Ready31 A) (b : Bounds31 Y) (s : {i,j,k} ∈ A.tiles)
    (hx : x<6) (hy : y<6) (hz : z<6)
    (pay : Bought f (6*L i+x) (6*L j+y) (6*L k+z) d) :
    (d:ℝ) ≤ room A f L {i,j,k} +
      (send Y f (L i) x j k + send Y f (L j) y k i + send Y f (L k) z i j) := by
  obtain ⟨ij,ik,jk⟩ := tile_ne A s
  have t := A.tile_triangle ij ik jk s
  rcases g.sphere.clique (x:=j) (u:=i) (y:=k) (g.sphere.rev t.2.2.2.1)
    (g.sphere.rev t.2.2.2.2.2) (g.sphere.rev t.2.2.2.2.1) with a|a
  · exact atTri g b a s hx hy hz pay
  have e : ({i,k,j}:Finset Person)={i,j,k} := by ext;simp;tauto
  have q := atTri g b a (e.symm ▸ s) hx hz hy pay.rot.rot.swap
  rw [e,sendComm _ _ _ _ k j,sendComm _ _ _ _ j i,sendComm _ _ _ _ i k,add_right_comm (send _ _ _ _ _ _)] at q
  exact q

theorem noneSent (h : f.Valid) (hx : x<6) :
    send Y f x x j k = 0 := by
  unfold send
  linarith only [h.transfer x hx x hx (chord Y j k)]

theorem unbilled {p : Price} {t : P16.Tr} (g : Ready31 A) (b : Bounds31 Y)
    (h : (Fold31.scheme p t).Valid) (l : ∀ i, L i<6)
    (s : Finset Person) (hs : s ∈ A.tiles) : 0 ≤ room A (Fold31.scheme p t) L s := by
  obtain ⟨i,j,k,tri,rfl⟩ := Plane.order_face g hs
  have a := diagonal h (l i) (l j) (l k)
  have e (x : ℕ) : 7*x = 6*x+x := by omega
  rw [e,e (L j),e (L k)] at a
  simpa only [Int.cast_zero,noneSent h (l _),add_zero] using atTri g b tri hs (l i) (l j) (l k) a

def income (f : Fold) (g i : ℕ) : ℤ := (g:ℤ)*B i + f.Q i

theorem everything (g : Ready31 A) (low : energy Y ≤ FP.V) (h : f.Valid) (l : ∀ i, L i<6) :
    (∑ s ∈ A.tiles, room A f L s) + ∑ i, (income f (A.neighbors i).card (L i):ℝ) ≤ 0 := by
  have pay := mul_le_mul_of_nonneg_left (f.p.hull_bound A g.geo h.price) P16.pos.le
  unfold room income
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,charge_sum g,charge_sum g,
    ← mul_sum,sum_const,g.tiles,nsmul_eq_mul]
  have bb : Rims.total A (fun i _ => (B (L i):ℝ)) =
      ∑ i, ((A.neighbors i).card:ℝ)*B (L i) := by simp [Rims.total,nsmul_eq_mul]
  rw [bb]
  push_cast
  rw [sum_add_distrib]
  linarith only [pay,h.baseline,Fold.cancel_angles g h l,mul_le_mul_of_nonneg_left low P16.pos.le]

end
end T31.Search.Packed.Wild.Settle
