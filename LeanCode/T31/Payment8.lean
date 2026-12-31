module
public import T31.R6.Packed

/-!
# One box of edge lengths

`Pay8 z` is the statement about the box `z`: if the hull of a minimizer is the triangulation of `z` and its
edge lengths lie in the box, then the minimizer is congruent to the configuration of the theorem. `pay8`
proves it from the checks of the box.
-/

@[expose] public section
namespace T31.Assembly.Production
open CaseGeometry Thomson31
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

/-- The box module may hide its inputs and expose only a single stamp. -/
def Pay8 (z : Cert.Stamp) : Prop :=
  ∀ {d : Parameters}, IsReference d → ∀ {Y : Config} (A : Faceted Y)
   {ρ : Equiv.Perm Label} (B : Faceted (Y ∘ ρ)), minimizes (Y ∘ ρ) → Ready31 B →
   One.Relabel A ρ B → One.IsRoot A ρ z.e → Cert.Net.Inside z.b (One.lengths z.e Y ρ) →
   T31.Congruent (Y ∘ ρ) (X d)

theorem plain8 {z : Cert.Stamp}
    (h : ∀ {Y : Config} {A : Faceted Y} {ρ : Equiv.Perm Label} {B : Faceted (Y ∘ ρ)},
      Ready31 B → One.Relabel A ρ B → One.IsRoot A ρ z.e →
      Cert.Net.Inside z.b (One.lengths z.e Y ρ) → One.PairTest B →
      385.530838064 < energy (Y ∘ ρ)) : Pay8 z := by
  intro d hd Y A ρ B hy g rel a b
  have st := stationary_of_minimizes hy
  have c := Orbit.minimum_ceiling hy
  have pt := T31.common_for_classify B hy (T31.p3 _ hy st c) g
  exact False.elim ((h g rel a b pt).not_ge c.le)

def Lower8 (D : Cert.Data) :=
  ∀ {Y : Config} {A : Faceted Y}, Ready31 A → One.HasCode A D → One.PairTest A → One.Box Y D →
     385.530838064 - ((D.mu:ℝ) / One.scale * (D.T / One.scale - Ball.Cert.Packed.dist D.C Y)) < energy Y

theorem onPrice8 {d : Parameters} (hd : IsReference d) {Y : Config} (A : Faceted Y)
    (hy : minimizes Y) (g : Ready31 A) {q : Cert.B4.Pack}
    (ok : Cert.B4.check q = true) (code : One.HasCode A q.r.d)
    (box : One.Box Y q.r.d) (lower : Lower8 q.r.d) (paid : Guarded q.r.d) :
    T31.Congruent Y (X d) := by
  by_contra neq
  have st := stationary_of_minimizes hy
  have c := Orbit.minimum_ceiling hy
  have pt : One.PairTest A := T31.common_for_classify A hy (T31.p3 Y hy st c) g
  have l := lower g code pt box
  have bad : 0 < (q.r.d.mu:ℝ) / One.scale *
      (q.r.d.T / One.scale - Ball.Cert.Packed.dist q.r.d.C Y) := by linarith only [c,l]
  rcases paid with zero | small | ⟨k,w,h⟩
  · rw [zero,Nat.cast_zero,zero_div,zero_mul] at bad
    exact (lt_irrefl _ bad)
  · have nn : 0 ≤ Ball.Cert.Packed.dist q.r.d.C Y := by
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
    (One.guard_sound g (One.start_top ok) code.graph box) neq
  exact bad.not_ge (mul_nonpos_of_nonneg_of_nonpos (by unfold One.scale; positivity)
    (sub_nonpos.mpr ex.le))

theorem pay8 {z : Cert.Stamp} {q : Cert.B4.Pack}
    (anchor : One.anchored z q.r.d = true) (ok : Cert.B4.check q = true)
    (paid : Guarded q.r.d) (lower : Lower8 q.r.d) : Pay8 z := by
  intro d hd Y A ρ B hy g rel a b
  obtain ⟨code,box⟩ := One.bind_stamp anchor (One.start_top ok) g rel a b
  exact onPrice8 hd B hy g ok code box lower paid

end
end T31.Assembly.Production
