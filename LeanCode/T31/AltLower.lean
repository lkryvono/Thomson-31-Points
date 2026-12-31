module
public import T31.Forest13

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Sorted
open Speed CaseGeometry Face Fix.G13 Words Rims
noncomputable section

def Ready (t : Sample) (y : ℕ) :=
  t.d.passes && Nat.blt t.q 972 && t.d.key t.k t.q y &&
  (Nat.blt t.k t.d.n && Nat.blt t.m t.d.m && Nat.blt t.n t.d.r)
def Linked (t : Sample) :=
  proved (G.node t.d.geom.N t.p) (G.node t.d.geom.N t.u) (G.node t.d.geom.N t.v)
    t.d.geom.W (row t.d.geom t.q)
def Complete (xs : List Sample) (y : ℕ) : Prop :=
  (xs.all fun t => Ready t y) = true ∧ ∀ t ∈ xs, Linked t

theorem lower {samples : List Sample} {s : Sector} {z y : ℕ}
    (a : Complete samples y) (b : Covered samples s z) :
    money y ≤ s.R + slope z * s.Δ := by
  obtain ⟨I,J,K,X,Y,Z,r,u,v,e,i,j,k,c⟩ := b.cell
  apply le_of_add_le_add_right
    (a:=s.A.const I.w + s.B.const J.w + s.C.const K.w + s.debit)
  rw [← s.physical e,mul_comm,← div_le_iff₀ Fix.pos]
  apply Face.P13.local_lower r u v
  intro w f x g y h
  obtain ⟨t,mem,data⟩ := c w f x g y h
  have P := List.all_eq_true.mp a.1 t mem
  simp only [Ready,Bool.and_eq_true,Nat.blt_eq] at P
  obtain ⟨⟨⟨d,q⟩,key⟩,⟨hk,hm⟩,hn⟩ := P
  obtain ⟨L,hl,hg⟩ := a.2 t mem data.a0 data.b0 data.c0 data.shift
  refine ⟨L,hl,Row.lower _ hg i j k ?_⟩
  rw [mul_div_cancel₀ _ Fix.pos.ne']
  exact t.d.credit d hm hn hk q key data.centre data.first data.second data.side

theorem trade {Y : Config} {A : Faceted Y} (d : Trade) {P : Plan} {r s : Label} {b i U z : ℕ}
    (g : Ready31 A) (hb : b<48) (hi : i<48)
    (h : mix d.J d.K U (G.byRow d.P) d.a d.u d.v d.y d.tax = true)
    (tax : 21*(mx (point d.a z) d.y-mn (point d.a z) d.y) ≤ 2*d.tax)
    (x : Complete d.xs (mat d.J b i)) (y : Complete d.ys (mat d.K b i))
    (l : d.Fits A P r s b) :
    price U b i ≤ P.part A r s - P.base r s + requested z*(P.face A r s).Δ/3000000 := by
  have t := mix_sound h (show 48*b+i<2304 by omega) (lower x l.left) (lower y l.right)
    (error_of tax (small_dev g P r s))
  change price U b i ≤ fee _ _ _ _ (price (G.byRow d.P) b i) at t
  rw [matByRow d.P hb hi,l.coeff] at t
  unfold fee at t
  unfold Plan.part
  linarith only [t,l.spoke]
end
end T31.Sorted

-- The local theorem audit includes private lemmas.
