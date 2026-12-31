module
public import T31.Payment8

/-!
`pay9` proves the statement `Pay8` about one box from a lower bound for the energy in the box (`Lower8`).
-/

@[expose] public section
namespace T31.Assembly.Production
open CaseGeometry Thomson31
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

/-- The new face checker may establish the lower bound without checking an old pack. -/
theorem onPrice9 {d : Parameters} (hd : IsReference d) {Y : Config} (A : Faceted Y)
    (hy : minimizes Y) (g : Ready31 A) {D : Cert.Data}
    (ok : Cert.topology D = true) (code : One.HasCode A D)
    (box : One.Box Y D) (lower : Lower8 D) (paid : Guarded D) :
    T31.Congruent Y (X d) := by
  by_contra neq
  have st := stationary_of_minimizes hy
  have c := Orbit.minimum_ceiling hy
  have pt : One.PairTest A := T31.common_for_classify A hy (T31.p3 Y hy st c) g
  have l := lower g code pt box
  have bad : 0 < (D.mu:ℝ) / One.scale *
      (D.T / One.scale - Ball.Cert.Packed.dist D.C Y) := by linarith only [c,l]
  rcases paid with zero | small | ⟨k,w,h⟩
  · rw [zero,Nat.cast_zero,zero_div,zero_mul] at bad
    exact (lt_irrefl _ bad)
  · have nn : 0 ≤ Ball.Cert.Packed.dist D.C Y := by
      unfold Ball.Cert.Packed.dist Ball.pairSum
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split <;> first | exact sq_nonneg _ | exact le_rfl
    rw [small,Nat.cast_zero,zero_div] at bad
    exact bad.not_ge (mul_nonpos_of_nonneg_of_nonpos (by unfold One.scale; positivity)
      (sub_nonpos.mpr nn))
  have le : E Y ≤ E (X d) := by
    rw [E_eq,E_eq]
    exact hy.2 _ ((admissible_iff _).mpr hd.2.1)
  have ex := Ball.Cert.Packed.exterior (Ball.Cert.families k) h hd
    ((admissible_iff _).mp hy.1) st le
    (One.guard_sound g ok code.graph box) neq
  exact bad.not_ge (mul_nonpos_of_nonneg_of_nonpos (by unfold One.scale; positivity)
    (sub_nonpos.mpr ex.le))

theorem pay9 {z : Cert.Stamp} {D : Cert.Data}
    (anchor : One.anchored z D = true) (ok : Cert.topology D = true)
    (paid : Guarded D) (lower : Lower8 D) : Pay8 z := by
  intro d hd Y A ρ B hy g rel a b
  obtain ⟨code,box⟩ := One.bind_stamp anchor ok g rel a b
  exact onPrice9 hd B hy g ok code box lower paid

end
end T31.Assembly.Production
