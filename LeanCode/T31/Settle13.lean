module
public import T31.Under13
public import T31.Contract16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Tariff
open Search Search.Packed Search.Packed.Star CaseGeometry Words Net Face Rims Lanes
noncomputable section

/-- The fold source includes the signed P16 table check, the tag check
and the star floor for one selected tag at each actual vertex. -/
structure FoldSource {Y : Config} (A : Faceted Y) (p : Label → ℕ) (B : ℕ) where
  src : Axes.Source
  pg : Program
  baseline : ℤ
  Q : ℕ → ℤ
  d : FP.Tags
  col : Label → ℕ
  cap : ℕ
  low : Label → ℤ
  co : Coloring A col cap
  fold : src.foldReady pg baseline Q = true
  tags : d.check ⟨(src.outer.c src.L).price,Axes.wage pg.W,Axes.fee (Axes.signs src.P 5),
    prices true pg.T,baseline,Q⟩ = true
  rows : ∀ i, ∃ t<d.m, d.H t=col i ∧ 10*(p i:ℤ)+low i ≤
    d.star A ⟨(src.outer.c src.L).price,Axes.wage pg.W,Axes.fee (Axes.signs src.P 5),
      prices true pg.T,baseline,Q⟩ col i t
  budget : 0 ≤ (∑ i, low i) + 10*(B:ℤ)

variable {Y : Config} {A : Faceted Y} {p : Label → ℕ} {B : ℕ}

theorem FoldSource.bound (s : FoldSource A p B) (g : Ready31 A) (b : Bounds31 Y)
    (hy : minimizes Y) : ∑ i, p i ≤ B := by
  choose L small hv z using s.rows
  have e : s.d.color L = s.col := funext hv
  have top := FP.Tags.upper (u:=L) g b
    (e.symm ▸ s.co : Coloring A (s.d.color L) s.cap)
    (s.src.fold_valid s.pg s.baseline s.fold) s.tags small
  have y : energy Y ≤ FP.V := (Orbit.minimum_ceiling hy).le
  have h := top.trans (mul_nonpos_of_nonneg_of_nonpos P16.pos.le (sub_nonpos.mpr y))
  simp_rw [← FP.Tags.score,e] at h
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => z i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at sum
  rw [← Int.cast_sum, Int.cast_nonpos] at h
  have w : (∑ i, (p i:ℤ)) ≤ (B:ℤ) := by linarith only [h,sum,s.budget]
  exact_mod_cast w

/-- Each of the four lanes may come from a different source. -/
def Evidence (A : Faceted Y) (p : Label → ℕ) (B : ℕ) :=
  (∃ s : Census.Source A, s.raw=p ∧ s.B≤(B:ℤ)) ∨
  (∃ s : Census.Source A, ∃ d : Census.Shift s, d.adjusted=p ∧ d.d.limit d.col s.B≤(B:ℤ)) ∨
  Nonempty (FoldSource A p B)

theorem Evidence.sum (g : Ready31 A) (bo : Bounds31 Y) (hy : minimizes Y)
    (h : Evidence A p B) : ∑ i, p i ≤ B := by
  rcases h with ⟨s,rfl,z⟩|⟨s,d,rfl,z⟩|⟨s⟩
  · exact_mod_cast (s.bound g hy).trans z
  · exact_mod_cast (d.bound g hy).trans z
  · obtain ⟨q⟩ := s
    exact q.bound g bo hy

variable {a : Book} {t : Tables31} {T : Target} {b : Size31} {d : Data31}
theorem price_ok (g : Ready31 A) (bo : Bounds31 Y) (hy : minimizes Y) (ok : a.check b d = true)
    (inputs : ∀ l, l<4 → 0<a.B l ∧
      ∃ order p, a.full t T order p l ∧ Evidence A p (a.B l)) : Star.PriceOK t T b d := by
  apply Book.settle ok
  intro l hl
  obtain ⟨k,o,u,h,q⟩ := inputs l hl
  exact ⟨k,o,u,h,q.sum g bo hy⟩
end
end T31.Tariff
