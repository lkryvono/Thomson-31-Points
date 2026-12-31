module
public import T31.QuadAngle
public import T31.QuadPlane

@[expose] public section
noncomputable section
namespace T31.Quad
open Real
set_option maxHeartbeats 600000
variable {a b c h s : Box} {x y z p : ℝ} (i j k : Rail) (q m : ℤ)
def Rail.L (i : Rail) : Line := ⟨rd i.a,rd i.b,rd i.k,rd i.d,rd i.w⟩

theorem turn_sound (hx : Has a x) : Has (i.T a) (i.L.turn x) :=
  (has_pt i.k).add ((has_pt i.d).mul hx)
theorem grad_sound (hv : divOK a b c = true)
    (sh : 0 < s.lo) (hs : Has s (√(det x y z))) (hp : Has h p) (hx : Has a x) (hy : Has b y) (hz : Has c z) :
    Has (xgrad i j k q m h s a b c) (grad i.L j.L k.L (rd q) p (rd m) x y z) := by
  simp only [divOK, decide_eq_true_eq] at hv
  obtain ⟨p1,_,p2,p3,p4,p5⟩ := hv
  have a2 := hx.mul hx
  have b2 := hy.mul hy
  have c2 := hz.mul hz
  have own' : Has (xown i a b c) (own i.L x y z) := by
    simpa only [xown,own,Rail.L,pow_two,div_eq_mul_inv] using
      (has_pt i.b).add ((((has_pt i.d).mul ((a2.sub b2).sub c2)).add
        ((two.mul (turn_sound i hx)).mul hx)).mul (((two.mul hy).mul hz).recPos p1))
  have off' (r : Rail) {u v : ℝ} {e f : Box} (hu : Has e u) (hw : Has f v)
      (hp : 0 < (2*(a*a)*f).lo) : Has (xoff r a e f) (off r.L x u v) := by
    simpa only [xoff,off,Rail.L,pow_two,div_eq_mul_inv] using ((turn_sound r hu).mul
      ((a2.add (hu.mul hu)).sub (hw.mul hw))).mul (((two.mul a2).mul hw).recPos hp)
  have aw' : Has (xaw i j k q a b c) (aw i.L j.L k.L (rd q) x y z) := by
    have d := xdot_sound hx
    have e := xdot_sound hy
    have f := xdot_sound hz
    have t := (((has_pt j.w).mul (f.sub (d.mul e))).add ((has_pt k.w).mul (e.sub (d.mul f)))).mul four
    simpa only [xaw,aw,Rail.L,pow_two,div_eq_mul_inv] using hx.mul ((has_pt i.w).add
      ((((has_pt q).mul ((b2.add c2).sub a2)).sub (t.mul (a2.recPos p4))).mul ((four.sub a2).recPos p5)))
  rw [grad, div_eq_mul_inv]
  exact (((own'.sub (off' j hy hz p2)).sub (off' k hz hy p3)).add
    (aw'.mul (hs.recPos sh))).sub ((has_pt m).mul (xdc_sound hp hx hy hz))

theorem mid_sound {t : ℤ} (ha : domain a = true) (hb : domain b = true) (hc : domain c = true)
    (hv : divOK a b c = true)
    (ang : compareCos t a.mid.lo b.mid.lo c.mid.lo = true) (pos : 0 ≤ q+i.w)
    (hx : Has a x) (hy : Has b y) (hz : Has c z) :
    rd (i.atMid q a.mid b.mid c.mid t).lo ≤ i.L.side (rd q) a.center b.center c.center := by
  simp only [divOK, decide_eq_true_eq] at hv
  have H := compare_sound (t:=t) (r:=a.mid.lo) (u:=b.mid.lo) (v:=c.mid.lo)
    (dom hb hy.center).2 (dom hc hz.center).2 ang
  have hn : 0 ≤ rd (q+i.w) := div_nonneg (by exact_mod_cast pos) spos.le
  have A := a.has_mid
  have B := b.has_mid
  have C := c.has_mid
  have u := ((has_pt i.a).add ((has_pt i.b).mul A)).add
    (((turn_sound i A).mul (((A.mul A).sub (B.mul B)).sub (C.mul C))).mul
     (((two.mul B).mul C).recPos hv.2.1))
  refine (u.add ((has_pt (q+i.w)).mul (has_pt t))).1.trans ?_
  rw [Line.side,Line.term,Line.phi,div_eq_mul_inv,pow_two,pow_two,pow_two,← show rd (q+i.w) = rd q + i.L.w from rd_add ..]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left H hn)
end T31.Quad

-- The local theorem audit includes private lemmas.
