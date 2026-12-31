module
public import T31.LabelClose

@[expose] public section

namespace T31.Labels
open CaseGeometry

/-- Assembly interface for signed and natural-number encodings alike. -/
def Deletes (P : Rates) (s : ℕ) :=
  ∀ {p T}, TableOK P p T → ∀ {Y : Config} {A : Faceted Y} {σ : Numbering},
    Face.Geometry A → Bounds31 Y → Realizes A σ s → 385.530839 < energy Y

theorem deletes {P : Rates} {w : Record} (ok : accept P w = true) : Deletes P w.code := by
  intro p T hp Y A σ g b r
  exact accepted hp g b r ok

theorem deletes_list {P : Rates} {ws : List Record} (ok : ws.all (accept P) = true)
    {w : Record} (mem : w ∈ ws) : Deletes P w.code :=
  deletes (List.all_eq_true.mp ok w mem)

theorem Deletes.above_V {P : Rates} {s : ℕ} (h : Deletes P s)
    {p T} (hp : TableOK P p T) {Y : Config} {A : Faceted Y} {σ : Numbering}
    (g : Face.Geometry A) (b : Bounds31 Y) (r : Realizes A σ s) : 385.530838064 < energy Y :=
  lt_trans (by norm_num) (h hp g b r)
end T31.Labels

-- The local theorem audit includes private lemmas.
