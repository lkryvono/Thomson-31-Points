module
public import T31.LabelDeletes

@[expose] public section

namespace T31.Labels
/-- Each certificate family is checked in short batches. The code list is
obtained by projection, so this interface introduces no external ID map. -/
def codes {α : Type} (code : α → ℕ) (rows : List (List α)) : List ℕ :=
  rows.flatMap (fun l => l.map code)
theorem codes_valid {α : Type} {code : α → ℕ} {ok : α → Bool} {P : Rates}
    {rows : List (List α)} (sound : ∀ r, ok r = true → Deletes P (code r))
    (checked : ∀ l ∈ rows, l.all ok = true) {s} (mem : s ∈ codes code rows) :
    Deletes P s := by
  obtain ⟨l,h,t⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,z,rfl⟩ := List.mem_map.mp t
  exact sound r (List.all_eq_true.mp (checked l h) r z)

theorem check_cons {α : Type} {ok : α → Bool} {x : List α} {xs : List (List α)}
    (h : x.all ok = true) (t : ∀ l ∈ xs, l.all ok = true) :
    ∀ l ∈ x::xs, l.all ok = true := by
  intro l mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact h
  · exact t l m

theorem check_nil {α : Type} {ok : α → Bool} :
    ∀ l ∈ ([] : List (List α)), l.all ok = true := by simp
end T31.Labels

-- The local theorem audit includes private lemmas.
