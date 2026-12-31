module
public import T31.TiltBox
@[expose] public section
noncomputable section
namespace T31.Trial.Tape
open Speed Lanes Axes
set_option maxRecDepth 8192
def referenced (d : Tape) (t : Unit) (b : ℕ) := ∀ j<3, ∃ k<d.dim,
   Segment.same ⟨t.cell j,t.a,b,j⟩ (d.pool k) = true
def lossT (d : Tape) (t : Unit) (a b : ℕ) :=
   Tilt.test (slab d.f t.a.N t.a.D d.W t.a.B 8) a 8 ∧
   (Tilt.useP t.a.N a b ∨ Tilt.test (slab d.f t.a.N t.a.D d.W t.a.B b) a b) ∧ Tilt.bs t.a.B a b
def outgoing (d : Tape) (A Q : ℕ → ℕ) (i b : ℕ) :=
  let t := d.atId i
  let k := t.to b
  let y := Tilt.badge d.f t.a.N d.W t.a.V t.a.B t.n t.T (A i) (Q i) b
  if Nat.beq k 0 then Nat.beq y (F.high t.n) else
    let a := d.atId (k-1)
    Nat.ble k i && Nat.beq a.coord t.coord && proper t.a a.a b &&
      G16.Red.covers t.n t.T y a.n a.T a.I

theorem rerouted {n T g m R I i : ℕ} (h : G16.Red.covers n T g m R I = true) (hi : i<n) :
    flag i g ∨ ∃ k<m, row T i = row R k := by
  simp only [G16.Red.covers,G16.fast_eq,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at h
  have a : flag i (Nat.lor g (Scatter.packed n T 12 I R m)) := by rw [h.2];exact flag_high hi
  rw [Scatter.packed_eq n T 12 I R m h.1] at a
  exact (flag_lor a).imp_right gather_sound

structure PaidT (d : Tape) (c : Axes.Source) (A Q : ℕ → ℕ) : Prop where
  cert : c.certified = true
  rows : All (d.rail c) 0 d.dim
  read : ∀ i<d.count, (d.atId i).reject = false →
    ∀ b, (d.atId i).used b ∨ b=8 → d.referenced (d.atId i) b
  vtx : ∀ i<d.count, (d.atId i).reject = false → Tilt.points (d.atId i).a.N (d.atId i).a.V
  err : ∀ i<d.count, (d.atId i).reject = false →
    ∀ b, (d.atId i).used b → d.lossT (d.atId i) (A i) b
  wt : All d.labels 0 d.count
  pay : All (fun i => (d.atId i).onBoxes (d.outgoing A Q i)) 0 d.count
namespace PaidT
variable {d : Tape} {c : Axes.Source} {A Q : ℕ → ℕ} (v : d.PaidT c A Q)
include v
theorem piece {t : Unit} {b : ℕ} (h : header d.f t.a.N d.W t.n t.T = true)
    (ok : d.referenced t b) : c.checked d.f d.g d.W t.cell t.a b t.n t.T = true := by
  rw [Axes.Source.checked,Bool.and_eq_true]
  refine ⟨h,ofAll ?_⟩
  intro j hj
  obtain ⟨k,hk,e⟩ := ok j hj
  exact (Segment.reuse e c d.f d.g d.W).trans (v.rows.get _ (by omega) (by omega))

theorem at_box {i b : ℕ} (hi : i<d.count) (r : (d.atId i).reject = false)
    (p : (d.atId i).used b) (ih : ∀ j < i, d.covered c (d.atId j)) :
    let t := d.atId i
    covers (c.schema d.f d.W) d.f t.a b t.n t.T (d.area t) := by
  let t := d.atId i
  have head := v.wt.get i (by omega) (by omega)
  simp only [labels,r,Bool.false_or,Bool.and_eq_true] at head
  have current := v.piece head.1 (v.read i hi r _ (.inl p))
  have parent := v.piece head.1 (v.read i hi r 8 (.inr rfl))
  have cost := v.err i hi r b p
  have ok := Unit.all (q:=d.outgoing A Q i) (v.pay.get i (by omega) (by omega)) r p
  dsimp only
  intro l hl x hx y hy z hz dom vert
  have finish : flag l (Tilt.badge d.f t.a.N d.W t.a.V t.a.B t.n t.T (A i) (Q i) b) →
      (c.schema d.f d.W).proves d.f (row t.T l) x y z := fun badge =>
    Tilt.hit v.cert current parent head.2 (v.vtx i hi r) cost.1 cost.2.1 cost.2.2 l hl badge hx hy hz vert
  simp only [outgoing] at ok
  split at ok
  · apply finish
    rw [Nat.beq_eq] at ok
    unfold t
    rw [ok]
    exact flag_high hl
  · rename_i e
    rw [Nat.beq_eq] at e
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
    obtain ⟨⟨⟨a,yc⟩,sub⟩,zq⟩ := ok
    rcases rerouted zq hl with o|⟨j,hj,e'⟩
    · exact finish o
    let dest := d.atId ((d.atId i).to b - 1)
    have w := ih ((d.atId i).to b-1) (by omega)
    have eq : d.area dest = d.area t := by
      unfold area Unit.cell dest;rw [yc]
    change row (d.atId i).T l = row dest.T j at e'
    rw [covered,eq] at w
    rw [e']
    exact covers.map sub w j hj x hx y hy z hz dom vert

theorem sound {i : ℕ} (hi : i<d.count) : d.covered c (d.atId i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases h : (d.atId i).reject with
    | true =>
      have e := v.pay.get i (by omega) (by omega)
      simp only [Unit.onBoxes,h,↓reduceIte] at e
      intro _ _ _ _ _ _ _ _ dom p
      exact (skip_sound p dom e).elim
    | false =>
      have a := fun b (p : (d.atId i).used b) =>
        v.at_box hi h p (fun j hj => ih j hj (hj.trans hi))
      cases z : (d.atId i).split with
      | true => exact covers.split (fun b hb => a b (by simpa [Unit.used,z] using hb))
      | false => exact a 8 (by simp [Unit.used,z])

theorem gives {i n T ix : ℕ} (z : d.gridOK i n T ix = true) :
    d.owns c n T ix := by
  simp only [gridOK,Nat.beq_eq,Nat.blt_eq,Bool.and_eq_true] at z
  obtain ⟨⟨⟨⟨hi,rfl⟩,rfl⟩,rfl⟩,ok⟩ := z
  have b := fun j hj => (Bool.and_eq_true _ _ |>.mp (all_true ok j hj)).1
  intro l hl r a u q x e dom
  exact v.sound hi _ hl _ a _ q _ e dom
    ⟨d.g.subset (b 0 (by decide)) a,d.g.subset (b 1 (by decide)) q,d.g.subset (b 2 (by decide)) e⟩
end PaidT
end T31.Trial.Tape
