module
public import T31.AxisMap
@[expose] public section
noncomputable section
namespace G16.Zone.Axis
open T31 T31.Face T31.Axes
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
variable {a : Axis} {g : Rail} {t : Till} {r : ℝ} {j : Nat}

theorem between {a : Axis} (l : a.rad 0<r) (u : r≤a.rad j) :
    ∃ k, k<j ∧ a.rad k<r ∧ r≤a.rad (k+1) := by
  induction j with
  | zero => exact (not_lt.mpr u l).elim
  | succ j ih =>
    by_cases v : a.rad j<r
    · exact ⟨j,by omega,v,u⟩
    obtain ⟨k,s,t⟩ := ih (le_of_not_gt v)
    exact ⟨k,by omega,t⟩
theorem ownership (l : a.rad j<r) (u : r≤a.rad (j+1))
    (p : a.tick (j+1)≤7470000000 ∨ 7470000000≤a.tick j)
    (q : a.tick (j+1)≤8520000000 ∨ 8520000000≤a.tick j) :
    Coeff.applies (a.level j) r ∧ decide (852/1000 < r) = a.upper j := by
  unfold rad at l u
  have x : a.tick (j+1)≤7470000000 → r≤0.747 := by
    intro w
    have : (a.tick (j+1):ℝ)≤7470000000 := by exact_mod_cast w
    linarith
  have y : a.tick (j+1)≤8520000000 → r≤0.852 := by
    intro w
    have : (a.tick (j+1):ℝ)≤8520000000 := by exact_mod_cast w
    linarith
  unfold Coeff.applies Face.C level upper
  by_cases b : a.tick (j+1) ≤ 8520000000
  · have z := y b
    have d : Nat.blt 8520000000 (a.tick (j+1))=false :=
      Bool.eq_false_iff.mpr (fun f => by have := Nat.blt_eq.mp f;omega)
    rw [d,decide_eq_false (by linarith : ¬ (852:ℝ)/1000 < r)]
    refine ⟨?_,rfl⟩
    by_cases w : a.tick (j+1) ≤ 7470000000
    · rw [Nat.ble_eq.mpr w];exact .inl ⟨rfl,x w⟩
    · have h : Nat.ble (a.tick (j+1)) 7470000000=false :=
        Bool.eq_false_iff.mpr (fun f => w (Nat.ble_eq.mp f))
      have v : (7470000000:ℝ)≤a.tick j := by exact_mod_cast p.resolve_left w
      rw [h,Nat.ble_eq.mpr b];exact .inr (.inl ⟨rfl,by linarith,z⟩)
  · have v : (8520000000:ℝ)≤a.tick j := by exact_mod_cast q.resolve_left b
    have h : Nat.ble (a.tick (j+1)) 7470000000=false :=
      Bool.eq_false_iff.mpr (fun f => by have := Nat.ble_eq.mp f;omega)
    have k : Nat.ble (a.tick (j+1)) 8520000000=false :=
      Bool.eq_false_iff.mpr (fun f => b (Nat.ble_eq.mp f))
    rw [h,k,Nat.blt_eq.mpr (lt_of_not_ge b)]
    exact ⟨.inr (.inr ⟨rfl,by linarith⟩),decide_eq_true (by linarith)⟩

theorem Fits.span (h : a.Fits g t) (v : 0.519<r ∧ r<1.0623) :
    ∃ j, Span a g t r j := by
  have l : a.rad 0 < r := by unfold rad;rw [h.first];norm_num;linarith
  have u : r ≤ a.rad (g.n-1) := by unfold rad;rw [h.last];norm_num;linarith
  obtain ⟨j,w,lo,hi⟩ := between l u
  have e : a.active j=true := by
    apply Nat.blt_eq.mpr
    have d : (a.tick j:ℝ) < a.tick (j+1) := by unfold rad at lo hi;linarith
    exact_mod_cast d
  have z := h.cover _ (Nat.zero_le _) w
  simp only [check,e,cond_true,Bool.and_eq_true] at z
  obtain ⟨_,⟨⟨⟨⟨⟨⟨p,q⟩,s⟩,f⟩,k⟩,y⟩,b⟩⟩ := z
  simp only [Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq] at p q s k y b
  have u := ownership lo hi p q
  have g : a.bin r=a.bucket j := by
    unfold bin bucket
    rw [← filter_match lo hi f]
    generalize a.cuts = L
    induction L with
    | nil => rfl
    | cons x L ih =>
      change (((x:ℝ) :: (do let d ← L; pure (d:ℝ))).filter fun y => decide (y<1000000*r)).length = _
      simp only [List.filter_cons] at *
      split <;> simp only [*,if_true,if_false,List.length_cons]
  refine ⟨j,by omega,e,?_,u.1,u.2,h.side (by omega) lo hi s,by rw [g];exact k,?_⟩
  · change Fix.v (_root_.Speed.C+a.tick j)≤r ∧ r≤Fix.v (_root_.Speed.C+a.tick (j+1))
    rw [band_point,band_point];exact ⟨lo.le,hi⟩
  · intro d
    rw [g]
    have m : j ≤ tip j d ∧ tip j d ≤ j+1 := by cases d <;> simp [tip]
    change j+1 < t.lo (a.bucket j)+t.span (a.bucket j) at b
    exact ⟨tip j d-t.lo (a.bucket j),by omega,by omega⟩
end G16.Zone.Axis
end
