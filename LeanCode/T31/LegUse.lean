module
public import T31.DuesUse
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane G16.Bridge G16.Production T31 T31.Axes T31.Rims T31.Words CAP T31.Lanes _root_.Speed
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem identical_eq {c : Colour} {Y y k : Nat} (e : identical c Y y=true)
    (b : y<2^96) (x : k<c.n) : G.get Y (6*(c.start+k))=y := by
  have v : slot (96*(6*c.n)) (Y >>> (576*c.start)) 0=G.replicateRows y 6 c.n :=
    by rw [show 96*(6*c.n)=576*c.n by omega];exact Nat.beq_eq.mp e
  have u : Short 6 y := by unfold Short;omega
  rw [spread_repeat (by decide) u] at v
  have z := congrArg (fun q => slot 96 q (6*k)) v
  rw [inner _ _ _ _ _ (by omega),slot_packSum 96 (6*c.n) (fun j => G.get y (j%6)) (fun j _ => slot_lt _ _ _) (6*k) (by omega)] at z
  rw [show 6*k%6=0 by omega,show G.get y 0 = y by
    change slot 96 y 0 = y
    rw [slot_eq,mul_zero,pow_zero,Nat.div_one,Nat.mod_eq_of_lt b]] at z
  rw [←z]
  change slot 96 Y (6*(c.start+k))=_
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [slot_bit,Nat.testBit_shiftRight]
  congr 2
  omega

variable {h : Hue} {d : Limiter} {p : Planes} {t : Till} {s : Pane.Sheet}
    {i j k o x l y : Nat} {c : Colour} {Y : Nat → Nat → Nat}
theorem doFlank (v : flankTest d h c Y i j k x o=true)
    (e : h.axis i j k o) (u : l<c.n) :
    permitted d h i j k o x (G.get (Y x o) (6*(c.start+l)))=true := by
  simp only [flankTest,fair_true e,cond_true,Bool.and_eq_true] at v
  rw [identical_eq v.2 (slot_lt _ _ _) u]
  exact v.1

theorem ChargedTips.all (h0 : ChargedTips d h p s t)
    (a : used p s i j k=true) (e : h.axis i j k o) (v : x<s.grid.n) :
    legs d h p s t i j k x=true := by
  have y := triple h0 e.1 e.2.1 e.2.2.1
  simp only [allLegs,a,cond_true] at y
  exact lane y _ v

theorem ChargedTips.first (h0 : ChargedTips d h p s t)
    (a : used p s i j k=true) (e : h.axis i j k o) (v : x<s.grid.n) :
    permitted d h i j k o x (rimPay (s.colour (p.idx i j k)) x)=true := by
  have y := h0.all a e v
  simp only [legs,Bool.and_eq_true] at y
  have z := lane y.1.1 _ e.2.2.2.1
  simpa only [rimTest,fair_true e,cond_true] using z

theorem ChargedTips.next (h0 : ChargedTips d h p s t)
    (a : used p s i j k=true) (e : h.axis i j k o) (g : h.axis j i k y)
    (v : x<s.grid.n) (u : l<(s.colour (p.idx i j k)).n) :
    permitted d h j i k y x (G.get (t.right x y) (6*((s.colour (p.idx i j k)).start+l)))=true := by
  have b := h0.all a e v
  simp only [legs,Bool.and_eq_true] at b
  exact doFlank (lane b.1.2 _ g.2.2.2.1) g u

theorem ChargedTips.last (h0 : ChargedTips d h p s t)
    (a : used p s i j k=true) (e : h.axis i j k o) (g : h.axis k i j y)
    (v : x<s.grid.n) (u : l<(s.colour (p.idx i j k)).n) :
    permitted d h k i j y x (G.get (t.left x y) (6*((s.colour (p.idx i j k)).start+l)))=true := by
  have b := h0.all a e v
  simp only [legs,Bool.and_eq_true] at b
  exact doFlank (lane b.2 _ g.2.2.2.1) g u
end G16.Zone
end
