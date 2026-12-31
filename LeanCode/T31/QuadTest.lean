module
public import T31.QuadGrad

@[expose] public section
noncomputable section
namespace T31.Quad
open Real
set_option maxHeartbeats 1300000
theorem test_sound {i j k : Rail} {q L : ℤ} {h a b c : Box} {w : Key}
    (ok : test i j k q h a b c w L = true)
    {x y z p : ℝ} (hp : Has h p) (hx : Has a x) (hy : Has b y) (hz : Has c z)
    (cap0 : 0 ≤ cap p x y z) : rd L ≤ value i.L j.L k.L (rd q) p 0 x y z := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,p1⟩,p2⟩,p3⟩,root⟩,ang1⟩,ang2⟩,ang3⟩,m0,u1,u2,u3,ok⟩ := ok
  have roots {r u v : ℝ} (hr : Has a r) (hu : Has b u) (hv : Has c v) :
      0 < det r u v ∧ Has w.s (√(det r u v)) := by
    apply root_sound root
    rw [det_cap,div_eq_mul_inv]
    exact (plane_sound one hr hu hv).mul (by simpa using quarter_has)
  have s0 : 0 < w.s.lo := by simp only [rootOK,decide_eq_true_eq] at root; exact root.1
  let F := value i.L j.L k.L (rd q) p (rd w.m)
  have rv := three_var (F:=F)
    (G:=grad i.L j.L k.L (rd q) p (rd w.m))
    (H:=fun r u v => grad j.L k.L i.L (rd q) p (rd w.m) u v r)
    (J:=fun r u v => grad k.L i.L j.L (rd q) p (rd w.m) v r u)
    (d:=xgrad i j k q w.m h w.s a b c) (e:=xgrad j k i q w.m h w.s b c a)
    (f:=xgrad k i j q w.m h w.s c a b) hx hy hz
    (by
      intro r u v hr hu hv
      have ar := dom ha hr
      have au := dom hb hu
      have av := dom hc hv
      have d1 := roots hr hu hv
      have d2 : 0 < det u v r ∧ Has w.s (√(det u v r)) := by
        rwa [show det u v r = det r u v by rw [det_cap,det_cap,cap_rot]]
      have d3 : 0 < det v r u ∧ Has w.s (√(det v r u)) := by
        rwa [show det v r u = det r u v by rw [det_cap,det_cap,← cap_rot 1 v r u]]
      refine ⟨⟨dvalue _ _ _ _ _ _ ar.1 au.1 av.1 ar.2 au.2 av.2 d1.1,
        grad_sound _ _ _ _ _ p1 s0 d1.2 hp hr hu hv⟩,⟨?_,grad_sound _ _ _ _ _ p2 s0 d2.2 hp hu hv hr⟩,
        ⟨?_,grad_sound _ _ _ _ _ p3 s0 d3.2 hp hv hr hu⟩⟩
      · unfold F
        simp_rw [← rotate i.L j.L k.L _ _ _ r _ v]
        exact dvalue _ _ _ _ _ _ au.1 av.1 ar.1 au.2 av.2 ar.2 d2.1
      · unfold F
        simp_rw [rotate k.L i.L j.L _ _ _ _ r u]
        exact dvalue _ _ _ _ _ _ av.1 ar.1 au.1 av.2 ar.2 au.2 d3.1)
  have t1 := mid_sound i q ha hb hc p1 ang1 u1 hx hy hz
  have t2 := mid_sound j q hb hc ha p2 ang2 u2 hy hz hx
  have t3 := mid_sound k q hc ha hb p3 ang3 u3 hz hx hy
  have t4 := ((has_pt w.m).mul (xcap_sound hp a.has_mid b.has_mid c.has_mid)).2
  have pos : 0 ≤ rd w.m := div_nonneg (by exact_mod_cast m0) spos.le
  have le := rd_le.mpr ok
  have add (a b : Box) : rd (a+b).lo = rd a.lo+rd b.lo := rd_add .. 
  have sub (a b : Box) : rd (a-b).lo = rd a.lo-rd b.hi := rd_sub ..
  simp only [add,sub] at le
  have e := rv.1
  unfold F value at e
  unfold value
  linarith only [e,le,t1,t2,t3,t4,mul_nonneg pos cap0]
end T31.Quad

-- The local theorem audit includes private lemmas.
