module
public import T31.Pages16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Trial
open Lanes Axes
open Face Face.P16 Face.Jet
noncomputable section
variable {c : Axes.Source}
theorem Book.raw_ok (a : Trial.Book)
    (z : a.check c false = true) :
    Search.P.RawOK (valid (c.outer.c c.L).price (wage a.W) (fee c.P)) (prices false a.T) := by
  apply raw_sorted
  intro i j k ij jk hk r u v d
  obtain ⟨hl,x,y,b⟩ := key_all (a.has_keys z) (i:=i) (j:=j) (k:=k) ⟨ij,jk,hk⟩
  let l := readRow false a.T i j k
  have g : Point (c.outer.c c.L).price (wage a.W) (fee c.P) (target false l) (lab false l 0) (lab false l 1) (lab false l 2) r u v :=
    a.all z d _ hl
  change lab false l 0 = i at x
  change lab false l 1 = j at y
  change lab false l 2 = k at b
  rw [x,y,b] at g
  exact (point_iff ..).mp g

theorem Book.fold_ordered (a : Trial.Book)
    (z : a.check c true = true)
    (i j k : ℕ) (ij : i≤j) (jk : j≤k) (hk : k<36) :
    foldValid (c.outer.c c.L).price (wage a.W) (fee c.P) i j k (target true (readRow true a.T i j k)) := by
  intro r u v d
  obtain ⟨hl,x,y,b⟩ := key_all (a.has_keys z) (i:=i) (j:=j) (k:=k) ⟨ij,jk,hk⟩
  have g := a.all z d _ hl
  change (folded (c.outer.c c.L).price (wage a.W) (fee c.P)).proves true
    (row a.T _) r u v at g
  have low := fun {j : ℕ} (hj : j<3) => foldLow (a.has_keys z) hl hj
  unfold Scheme.proves Point at g
  rw [foldBridge (by decide : 0<3) (low (by decide)),foldBridge (by decide : 1<3) (low (by decide)),
    foldBridge (by decide : 2<3) (low (by decide))] at g
  unfold readRow at x y b
  rw [x,y,b] at g
  exact g

theorem Book.fold_ok (a : Trial.Book)
    (z : a.check c true = true) :
    ∀ i j k, i<36 → j<36 → k<36 → foldValid (c.outer.c c.L).price (wage a.W) (fee c.P) i j k (prices true a.T i j k) := by
  intro i j k hi hj hk
  have e := a.fold_ordered z
  unfold prices Face.P16.normalize
  split
  · split
    · exact e i j k (by omega) (by omega) hk
    · split
      · exact (e i k j (by omega) (by omega) hj).rot.swap.rot.rot
      · exact (e k i j (by omega) (by omega) hj).rot
  · split
    · exact (e j i k (by omega) (by omega) hk).swap
    · split
      · exact (e j k i (by omega) (by omega) hi).rot.rot
      · exact (e k j i (by omega) (by omega) hi).rot.swap
end
end T31.Trial
