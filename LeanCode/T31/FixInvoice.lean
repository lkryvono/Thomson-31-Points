module
public import T31.FixShape

@[expose] public section
namespace T31.One.Lane.Fix
open Cert Face Set
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8192
variable {a b c : SideBox} {r u v : ℝ}

private theorem single (n : ℕ) (p : 0 < val n) (q : val n ≤ 1) : E ⟨n,n⟩ (val n) 1 :=
  ⟨⟨le_rfl,le_rfl⟩,by rw [abs_of_pos p,Nat.cast_one];exact q⟩

private theorem scale_charge (n w a c : ℝ) (s : n*(w*w) ≤ n*(a*scale))
    (p : n*a*scale ≤ c*(8*scale)*scale) : scale*(n/scale)*(w/scale)^2/8 ≤ c := by
  norm_num [scale] at s p ⊢
  linarith only [s,p]

theorem feasible (x : Side a r) (y : Side b u) (z : Side c v)
    (ok : 0 ≤ slack r u v) (p : 0 < Lane.gram r u v) (l : Lane.gram r u v ≤ 1) :
    big ≤ top a b c ∧ big ≤ support (top a b c) a b c := by
  let h := top a b c
  obtain ⟨le,up⟩ := top_bounds x y z l
  have pos := p.trans_le le
  have hp : big ≤ h := by
    have e : 0 < ((h:ℝ)-big)/scale := pos
    rw [lt_div_iff₀ scale_pos,zero_mul,sub_pos,Nat.cast_lt] at e
    exact e.le
  have d := single h pos up
  have e := d.add d
  have q := (((e.add e).mul (one.sub height)).sub (height.mul ((x.sq.mul y.sq).mul z.sq))).hi
  have s : 0 ≤ val (support h a b c) := by
    apply le_trans _ q
    unfold slack at ok
    change Lane.gram r u v ≤ val h at le
    linarith only [le,ok]
  rw [val,le_div_iff₀ scale_pos,zero_mul,sub_nonneg,Nat.cast_le] at s
  exact ⟨hp,s⟩

def correction (a b c : SideBox) : I :=
  Cert.addI (Cert.mulI (Cert.mulI (cst 800000000000) (subI uno ht)) (subI a.x (cof a b c)))
    (Cert.mulI (Cert.mulI (Cert.mulI twice ht) b.x) c.x)
def chargeH (a b c : SideBox) : ℝ := ((↑((correction a b c).h-big)):ℝ)/scale

theorem loss_bound (x : Side a r) (y : Side b u) (z : Side c v) :
    lossH r u v ≤ chargeH a b c := by
  have e : E (cst 800000000000) 8 8 := by
    have p := E.cst 8
    norm_num only [Nat.cast_ofNat] at p
    exact p
  have q := (((e.mul (one.sub height)).mul (x.sq.sub (cof_box x y z))).add
    (((two.mul height).mul y.sq).mul z.sq)).hi
  refine le_trans q ?_
  exact div_le_div_of_nonneg_right (sub_up ..) scale_pos.le

theorem charge_bound (a b c : SideBox) :
    scale * chargeH a b c * (val a.r.h - val a.r.l)^2/8 ≤ (penalty a b c:ℝ) ∨
    a.r.h < a.r.l := by
  rcases lt_or_ge a.r.h a.r.l with e|e
  · exact Or.inr e
  left
  let w := a.r.h - a.r.l
  let n := (correction a b c).h - big
  have one : ((w:ℝ)*(w:ℝ)) ≤ (width2 a:ℝ)*scale := by
    have u := le_ceil (w*w) unit (by decide)
    rw [Nat.cast_mul,unit_cast] at u
    exact u
  have two : (n:ℝ)*(width2 a:ℝ) ≤ (penalty a b c:ℝ)*(8*scale) := by
    have u := le_ceil (n*width2 a) 800000000000 (by decide)
    rw [Nat.cast_mul,show (↑(800000000000:ℕ):ℝ)=8*scale by norm_num [scale]] at u
    exact u
  have r : val a.r.h - val a.r.l = (w:ℝ)/scale := by
    unfold w val
    rw [Nat.cast_sub e]
    ring
  rw [r]
  change scale*((n:ℝ)/scale)*((w:ℝ)/scale)^2/8 ≤ _
  have s := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg n (α:=ℝ))
  have p := mul_le_mul_of_nonneg_right two scale_pos.le
  exact scale_charge _ _ _ _ s p
end
end T31.One.Lane.Fix

-- The local theorem audit includes private lemmas.
