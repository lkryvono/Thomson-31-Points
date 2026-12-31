module
public import T31.StepsC
public import T31.CapBase

@[expose] public section
namespace T31.Two
theorem support31 {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U) : Cap Y 0.845 := by
  by_contra no
  obtain ⟨n,H,hn,lo,hi,top,a,inj,onA,spread⟩ :=
    spread_plane hy.1 (by norm_num) (by norm_num) (cap835 hy.1 hu) no
  have side : ∀ j, 519/1000 ≤ ‖Y (a j) - Y (a (j+1))‖ := by
    intro j
    have ne := inj.ne ((by decide : ∀ j : Fin 3, j ≠ j+1) j)
    have h := separation31 hy hu _ _ ne
    rw [chord] at h; linarith
  exact planeCExclude hy hu hn top a inj onA side spread (by linarith) (by linarith)
end T31.Two

-- The local theorem audit includes private lemmas.
