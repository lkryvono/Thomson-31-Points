module
public import T31.R6.RingSum
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section

namespace T31.Rims
open CaseGeometry Face Finset Function Assembly
noncomputable section
set_option maxHeartbeats 800000
variable {Y : Config} {A : Faceted Y} {i : Label}

structure Wheel (A : Faceted Y) (i : Label) (v : ℕ → Label) : Prop where
  edge : ∀ t, A.Edge i (v t)
  next : ∀ t, A.atlas.turn (v t) i = v (t+1)
  back : ∀ t, A.atlas.turn i (v (t+1)) = v t
  wrap : ∀ t, v (t % deg A i) = v t
  inj : Set.InjOn v ↑(range (deg A i))
  entire : (range (deg A i)).image v = A.neighbors i

theorem wheel_exists (g : Ready31 A) (i : Label) : ∃ v, Wheel A i v := by
  let N := A.neighbors i
  have E (j : N) : A.Edge i j.val := (A.neighbor_iff ..).mp j.property
  let f : N → N := fun j => ⟨A.atlas.turn j.val i,(A.neighbor_iff ..).mpr
    (g.sphere.post (g.sphere.rev (E j)))⟩
  have hf : Injective f := by
    intro x y he
    exact Subtype.ext (g.sphere.inj (g.sphere.rev (E x)) (g.sphere.rev (E y)) (congrArg Subtype.val he))
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (g.four i))
  let x : N := ⟨a,ha⟩
  let v (k : ℕ) := (f^[k] x).val
  let d := minimalPeriod f x
  have pos : 0 < d := minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts x)
  have st (t) : A.atlas.turn (v t) i = v (t+1) := by
    unfold v
    rw [iterate_succ_apply']
  have wr (t) : v (t%d) = v t := by simp [v,d]
  have inj : Set.InjOn v ↑(range d) := by
    intro m hm n hn eq
    exact iterate_injOn_Iio_minimalPeriod (f:=f) (x:=x) (mem_range.mp hm) (mem_range.mp hn)
      (Subtype.ext eq)
  have full : (range d).image v = A.neighbors i := by
    ext j
    constructor
    · intro hj
      obtain ⟨t,_,rfl⟩ := mem_image.mp hj
      exact (f^[t] x).property
    · intro hj
      refine g.sphere.cycle i (· ∈ (range d).image v) ?_ a
        (g.sphere.rev (E x)) (mem_image.mpr ⟨0,mem_range.mpr pos,rfl⟩)
          j (g.sphere.rev ((A.neighbor_iff ..).mp hj))
      intro y _ hy
      obtain ⟨t,_,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨(t+1)%d,mem_range.mpr (Nat.mod_lt _ pos),(wr _).trans (st _).symm⟩
  have hd : deg A i = d := by rw [deg,← full,card_image_of_injOn inj,card_range]
  refine ⟨v,fun t => E (f^[t] x),st,?_,hd.symm ▸ wr,hd.symm ▸ inj,hd.symm ▸ full⟩
  intro t
  have tr := step g (i:=i) (j:=v t) (E (f^[t] x))
  rw [st] at tr
  exact tr.b.next

theorem Wheel.collect {v : ℕ → Label} (w : Wheel A i v) (f : Label → ℝ) :
    ∑ j ∈ A.neighbors i, f j = ∑ n ∈ range (deg A i), f (v (n+1)) := by
  rw [← w.entire,sum_image w.inj]
  have e : v (deg A i) = v 0 := by simpa using (w.wrap (deg A i)).symm
  have h := sum_range_succ' (fun n => f (v n)) (deg A i)
  rw [sum_range_succ,e] at h
  exact add_right_cancel h

end
end T31.Rims
