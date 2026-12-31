module
public import T31.Align16
public import T31.Entry34

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Trial.Tape
open Speed Lanes Axes
noncomputable section
namespace Paid
variable {d : Tape} {c : Axes.Source} {m : ℕ → ℕ} (v : d.Paid c m)
include v

theorem piece {t : Unit} {b : ℕ} (h : header d.f t.a.N d.W t.n t.T = true)
    (ok : every (fun j => d.found t b j) 3 = true) :
    c.checked d.f d.g d.W t.cell t.a b t.n t.T = true := by
  rw [Axes.Source.checked,Bool.and_eq_true]
  refine ⟨h,ofAll ?_⟩
  intro j hj
  have e := all_true ok j hj
  simp only [found,Bool.and_eq_true,Nat.blt_eq] at e
  exact (Segment.reuse e.2 c d.f d.g d.W).trans (v.rows.get _ (Nat.zero_le _) (by simpa using e.1))

theorem at_box {i b : ℕ} (hi : i<d.count) (r : (d.atId i).reject = false)
    (p : (d.atId i).used b) (ih : ∀ j < i, d.covered c (d.atId j)) :
    let t := d.atId i
    covers (c.schema d.f d.W) d.f t.a b t.n t.T (d.area t) := by
  let t := d.atId i
  have head := v.wt.get i (by omega) (by omega)
  have corners := v.vtx.get i (by omega) (by omega)
  have loss := v.err.get i (by omega) (by omega)
  simp only [labels,geometry,charge,r,Bool.false_or,Bool.and_eq_true] at head corners loss
  have current := v.piece head.1 (Unit.all (q:=fun b => every (fun j => d.found (d.atId i) b j) 3)
    (v.read.get i (by omega) (by omega)) r p)
  have ok := Unit.all (v.pay.get i (by omega) (by omega)) r p
  dsimp only
  intro l hl x hx y hy z hz dom vert
  have finish : flag l (verdict d.f d.W t.a b t.n t.T) →
      (c.schema d.f d.W).proves d.f (row t.T l) x y z := by
    intro badge
    have regular : lossCheck d.f t.a.N t.a.D d.W t.a.B b = true →
        (c.schema d.f d.W).proves d.f (row t.T l) x y z := by
      intro cost
      have g : basics d.f d.W t.a b t.n t.T = true := by
        simp only [basics,Bool.and_eq_true]
        exact ⟨⟨head,corners⟩,cost⟩
      exact hit (c.rows d.f d.g d.W v.cert current) g hl badge hx hy hz vert
    cases hs : (d.atId i).split with
    | false =>
      simp only [Unit.used,hs,Bool.false_eq_true,↓reduceIte] at p
      apply regular
      rw [p]; exact loss.1
    | true =>
      simp only [Unit.used,hs,↓reduceIte] at p
      have top := v.parent.get i (by omega) (by omega)
      simp only [Tape.above,hs,Bool.not_true,Bool.false_or] at top
      have u := loss.2
      simp only [hs,Bool.not_true,Bool.false_or] at u
      have q := all_true u _ p
      split at q
      · exact Axes.Source.paid v.cert current (v.piece head.1 top)
          head.2 corners loss.1 q l hl badge hx hy hz vert
      · exact regular q
  simp only [send] at ok
  split at ok
  · apply finish
    rw [Nat.beq_eq] at ok
    change flag l (verdict d.f d.W (d.atId i).a b (d.atId i).n (d.atId i).T)
    rw [ok]
    exact flag_high hl
  · rename_i e
    rw [Nat.beq_eq] at e
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
    obtain ⟨⟨⟨a,yc⟩,sub⟩,zq⟩ := ok
    rcases route_sound zq hl with o|⟨j,hj,e'⟩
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
      simp only [costs,Unit.onBoxes,h,↓reduceIte] at e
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
end Paid
end
end T31.Trial.Tape
