module
public import T31.Tile16

@[expose] public section
namespace T31.Lanes
open Speed
noncomputable section

def child (x y z : Bool) := x.toNat+2*y.toNat+4*z.toNat
def band (N j : ℕ) (x : Bool) := Set.Icc (coord N j x.toNat) (coord N j (x.toNat+1))

theorem sides : ∀ x y z : Bool,
    child x y z < 8 ∧
    lowerIndex (child x y z) 0 = x.toNat ∧ upperIndex (child x y z) 0 = x.toNat+1 ∧
    lowerIndex (child x y z) 1 = y.toNat ∧ upperIndex (child x y z) 1 = y.toNat+1 ∧
    lowerIndex (child x y z) 2 = z.toNat ∧ upperIndex (child x y z) 2 = z.toNat+1 := by
  decide +kernel

theorem halves {r : ℝ} {N j : ℕ} (hj : j<3) (h : r ∈ span N 8 j) :
    ∃ x, r ∈ band N j x := by
  have a : r ∈ Set.Icc (coord N j 0) (coord N j 2) := h
  rcases le_total r (coord N j 1) with g|g
  · exact ⟨false,a.1,g⟩
  · exact ⟨true,g,a.2⟩

theorem tile_split {a : Tile} {r u v : ℝ} (h : contains a 8 r u v) :
    ∃ b<8, contains a b r u v := by
  obtain ⟨x,p⟩ := halves (by decide : 0<3) h.1
  obtain ⟨y,q⟩ := halves (by decide : 1<3) h.2.1
  obtain ⟨z,t⟩ := halves (by decide : 2<3) h.2.2
  obtain ⟨e,i,j,k,l,m,n⟩ := sides x y z
  refine ⟨_,e,?_⟩
  simp only [contains,span,i,j,k,l,m,n]
  exact ⟨p,q,t⟩

def proper (a t : Tile) (b : ℕ) :=
  every (fun j => Nat.ble (at64 (pos t.N j 0) 0) (at64 (pos a.N j (lowerIndex b j)) 0) &&
    Nat.ble (at64 (pos a.N j (upperIndex b j)) 0) (at64 (pos t.N j 2) 0)) 3

theorem mapped {a t : Tile} {b : ℕ} (h : proper a t b = true) (j : ℕ) (hj : j<3) :
    span a.N b j ⊆ span t.N 8 j := by
  unfold proper at h
  have g := all_true h j hj
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at g
  exact Set.Icc_subset_Icc (Fix.mono g.1) (Fix.mono g.2)

variable {s : Scheme} {R : Region} {f : Bool} {W T b n m U I : ℕ} {a t : Tile}
theorem covers.map (h : proper a t b = true) (e : covers s f t 8 n T R) :
    covers s f a b n T R := by
  intro l hl r hr u hu v hv dom p
  exact e l hl r hr u hu v hv dom ⟨mapped h 0 (by decide) p.1,
    mapped h 1 (by decide) p.2.1,mapped h 2 (by decide) p.2.2⟩

theorem covers.split (h : ∀ k<8, covers s f a k n T R) : covers s f a 8 n T R := by
  intro l hl r hr u hu v hv dom p
  obtain ⟨k,hk,e⟩ := tile_split p
  exact h k hk l hl r hr u hu v hv dom e

theorem covers.done (z : Rows s f W a b n T R) (h : basics f W a b n T = true)
    (ok : Nat.beq (verdict f W a b n T) (F.high n) = true) :
    covers s f a b n T R := by
  intro l hl r hr u hu v hv _ p
  exact hit z h hl (by rw [Nat.beq_eq] at ok; rw [ok]; exact flag_high hl) hr hu hv p

theorem covers.reduce (z : Rows s f W a b n T R) (h : basics f W a b n T = true)
    (g : routeOK n T (verdict f W a b n T) m U I = true)
    (k : covers s f a b m U R) : covers s f a b n T R := by
  intro l hl r hr u hu v hv dom p
  rcases route_sound g hl with o|⟨j,hj,e⟩
  · exact hit z h hl o hr hu hv p
  · change row T l = row U j at e
    rw [e]
    exact k j hj r hr u hu v hv dom p
end
end T31.Lanes
