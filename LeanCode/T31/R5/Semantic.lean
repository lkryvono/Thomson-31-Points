module
public import T31.R5.Slot
public import T31.R5.Range
public import T31.R5.Bind

@[expose] public section
namespace T31.Ball.Cert
set_option maxHeartbeats 1500000
noncomputable section

theorem scalar_sound {T : Table} {D : Dat} {k : ℕ} (ok : rowOK T D k = true)
    (hg : T.g ≤ 1073741824) (hv : T.V ≤ 2^84)
    {s : ℝ} (hs1 : ((T.row k).S : ℝ) ≤ 2^30*s) (hs2 : 2^30*s < (T.row k).S+2) :
    SlotOK T.gamma T.radius (fun j => wt (CAP.slot 484 D.b k) j) s
      ((T.row k).lo/(10:ℝ)^11) ((T.row k).hi/(10:ℝ)^11) := by
  intro r q L hr lo hi hq hL hR hp
  obtain ⟨hs,hS,d,neg,hd,h0,h1,e⟩ := row_data ok hs1 hs2 lo hi hq hL hR hp
  simp only [sideOK,Bool.and_eq_true,decide_eq_true_eq] at hd
  obtain ⟨⟨⟨hf,_⟩,_⟩,hc⟩ := hd
  unfold Table.radius at hR
  let t := q-(r-s)^2
  let δ := (T.V:ℝ)-(16777216+d.F)*(2^30*(r-s))^2
  have ht : 0 ≤ 2^84*t := by unfold t; linarith only [hq]
  have hw : 2^84*t ≤ δ := by unfold t δ; linarith only [e,hR]
  obtain ⟨x,⟨a,b⟩,eu⟩ := Bern.along (Or.inr ⟨ht,hw⟩)
  let w := 1073741824*x
  have h : w*δ=1073741824*(2^84*t) := by unfold w; rw [eu]; ring
  have E := cover_sound hg hv hf hS hs (u := r-s) (by linarith only [hr]) hs1 hs2 h
    _ _ _ _ _ hc (by split <;> rename_i hh <;> simpa [hh] using h0)
    (by split <;> rename_i hh <;> simpa [hh] using h1)
    (by unfold w; push_cast; positivity) (by unfold w; push_cast; linarith only [b]) L e
    (by unfold t; linarith only [hR])
  rw [show (r-s)^2+t=q by unfold t; ring, show s+(r-s)=r by ring] at E
  exact E

def data (T : Table) (D : Dat) (a : Spec) : Data 31 :=
  ⟨103129/10000,T.radius,a.v/(10:ℝ)^11,T.gamma,
    (fun i j => a.W.lo i j/(10:ℝ)^11), (fun i j => a.W.hi i j/(10:ℝ)^11), wf D⟩

theorem slots_all {T : Table} {D : Dat} {a : Spec}
    {d : Thomson31.Parameters} (hd : Thomson31.IsReference d) (hb : binds T D a.W = true)
    (hc : (List.range 94).all (rowOK T D) = true) (hg : T.g ≤ 1073741824) (hv : T.V ≤ 2^84)
    (i j : Fin 31) (ij : i < j) : SlotOK T.gamma T.radius (wf D i j) (chord (Thomson31.X d) i j)
      ((data T D a).lo i j) ((data T D a).hi i j) := by
  obtain ⟨hk,lo,hi,h1,h2,_⟩ := binds_sound hd hb i j ij
  have z := scalar_sound (List.all_eq_true.mp hc _ (List.mem_range.mpr hk)) hg hv h1 h2
  rw [lo,hi] at z
  exact z

end
end T31.Ball.Cert
