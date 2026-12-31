module
public import T31.QuadCalc
public import T31.QuadBoxSound
public import T31.QuadLocal

@[expose] public section
noncomputable section
namespace T31.Quad
variable {a b d : Box} {x y : ℝ} {f f' : ℝ → ℝ}
theorem at_slope (hx : Has a x) (hy : Has a y)
    (der : ∀ s, Has a s → HasDerivAt f (f' s) s)
    (gt : x < y) : ∃ t, Has a t ∧ f y - f x = f' t * (y - x) := by
  have sub (s : ℝ) (h : s ∈ Set.Icc x y) : Has a s := ⟨hx.1.trans h.1,h.2.trans hy.2⟩
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f f' gt
    (fun s h => (der s (sub s h)).continuousAt.continuousWithinAt)
    (fun s h => der s (sub s (Set.Ioo_subset_Icc_self h)))
  exact ⟨t,sub t (Set.Ioo_subset_Icc_self ht),((eq_div_iff (sub_pos.mpr gt).ne').mp eq).symm⟩

theorem delta (hx : Has a x) (hy : Has a y) (hy' : Has b y)
    (der : ∀ s, Has a s → HasDerivAt f (f' s) s)
    (g : ∀ s, Has a s → Has d (f' s)) : Has (d*(a-b)) (f x - f y) := by
  obtain ⟨t,ht,e⟩ : ∃ t, Has a t ∧ f x - f y = f' t * (x - y) := by
    rcases lt_trichotomy y x with h|h|h
    · exact at_slope hy hx der h
    · exact ⟨x,hx,by rw [h];ring⟩
    obtain ⟨t,ht,e⟩ := at_slope hx hy der h
    exact ⟨t,ht,by linear_combination -e⟩
  rw [e]
  exact (g t ht).mul (hx.sub hy')

def Box.center (a : Box) := rd ((a.lo+a.hi)/2)

theorem Has.center (h : Has a x) : Has a a.center := by
  have q := rd_le.mp (h.1.trans h.2)
  exact ⟨rd_le.mpr (by omega),rd_le.mpr (by omega)⟩
theorem Box.has_mid (a : Box) : Has a.mid a.center := has_pt _

theorem three_var {a b c d e f : Box} {x y z : ℝ} {F G H J : ℝ → ℝ → ℝ → ℝ}
    (hx : Has a x) (hy : Has b y) (hz : Has c z)
    (der : ∀ r u v, Has a r → Has b u → Has c v →
     (HasDerivAt (fun t => F t u v) (G r u v) r ∧ Has d (G r u v)) ∧
     (HasDerivAt (fun t => F r t v) (H r u v) u ∧ Has e (H r u v)) ∧
     (HasDerivAt (fun t => F r u t) (J r u v) v ∧ Has f (J r u v))) :
    Has (radius a b c d e f) (F x y z - F a.center b.center c.center) := by
  have dx := delta (f:=fun t => F t y z) (f':=fun t => G t y z) hx hx.center a.has_mid
    (fun s h => (der _ _ _ h hy hz).1.1) (fun s h => (der _ _ _ h hy hz).1.2)
  have dy := delta (f:=fun t => F a.center t z) (f':=fun t => H a.center t z) hy hy.center b.has_mid
    (fun s h => (der _ _ _ hx.center h hz).2.1.1) (fun s h => (der _ _ _ hx.center h hz).2.1.2)
  have dz := delta (f:=fun t => F a.center b.center t) (f':=fun t => J a.center b.center t) hz hz.center c.has_mid
    (fun s h => (der _ _ _ hx.center hy.center h).2.2.1) (fun s h => (der _ _ _ hx.center hy.center h).2.2.2)
  convert! (dx.add dy).add dz using 1
  ring
end T31.Quad

-- The local theorem audit includes private lemmas.
