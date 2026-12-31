module
public import T31.Alg13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix.G13
open Speed
open Face (Branch Jet Δ Δ_swap)
open Face.Chord
noncomputable section

def base (A : Fix.Side) := (A.r.pp (oneI.a A.t)).half
def qdot (A : Fix.Side) := oneI.s ((exactI (Nat.add C 7500000000)).pp A.u)
def ci (A : Fix.Side) (H : J) := ((qdot A).xp (base A).inv).a H
def other (A B D : Fix.Side) (H : J) :=
  (((dot D A B).m (ci A H)).s (A.r.pp B.t)).xp (base A).inv
def summed (A B D : Fix.Side) (H : J) :=
  let f := oneI.a A.t
  let d := (f.s B.t).s D.t
  (oneI.s (((B.t.a D.t).pp (f.a A.u)).pp (f.pp f).inv)).s (((d.xp A.r).m H).xp f.inv)

variable {A B D : Fix.Side} {H G : J} {r s t x y : ℝ}

theorem mem_base (a : Good A r) : Mem (base A) (b r) := by
  rw [show b r = r*(1+Jet.dot.v r)/2 by simp only [b,Jet.dot];ring]
  exact (a.rmem.pp (one_mem.add a.prod)).half
theorem mem_qdot (a : Good A r) : Mem (qdot A) (bp r) := by
  have t : Mem (exactI (Nat.add C 7500000000)) ((3:ℝ)/4) := by
    have e : v (Nat.add C 7500000000) = (3:ℝ)/4 := by
      change v 288230383651711744 = (3:ℝ)/4
      norm_num [v,C,sc]
    exact e ▸ exact_mem _
  rw [show bp r = 1-(3:ℝ)/4*r^2 by unfold bp;ring]
  exact one_mem.s (t.pp a.len)

theorem mem_other (a : Good A r) (y : Good B s) (z : Good D t)
    (u : Mem H (h r (Jet.dot.v s) (Jet.dot.v t))) :
    Mem (other A B D H) (qj r (Jet.dot.v s) (Jet.dot.v t)) := by
  have g := (mem_base a).inv
  have f := ((mem_qdot a).xp g).add u
  have t := (((z.dot a y).mul f).s (a.rmem.pp y.prod)).xp g
  convert t using 1 <;> try rfl
  unfold qj p
  simp only [div_eq_mul_inv]
  ring

theorem mem_summed (a : Good A r) (y : Good B s) (z : Good D t)
    (u : Mem H (h r (Jet.dot.v s) (Jet.dot.v t))) (pr : 0<r) (hz : (Jet.dot.v r)^2 < 1) :
    Mem (summed A B D H) (qs r (Jet.dot.v s) (Jet.dot.v t)) := by
  have f := one_mem.add a.prod
  have e := (f.s y.prod).s z.prod
  have m := (one_mem.s (((y.prod.add z.prod).pp (f.add a.len)).pp (f.pp f).inv)).s
    (((e.xp a.rmem).mul u).xp f.inv)
  convert m using 1 <;> try rfl
  rw [qs_eq pr hz]
  unfold p1 da d h
  simp only [div_eq_mul_inv,pow_two]
  ring
end
end T31.Fix.G13
