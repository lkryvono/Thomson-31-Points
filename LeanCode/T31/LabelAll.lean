module
import all T31.Certificates.LabelLate.LabelLate0
import all T31.Certificates.LabelLate.LabelLate1
import all T31.Certificates.LabelLate.LabelLate2
import all T31.Certificates.LabelLate.LabelLate3
import all T31.Certificates.LabelLate.LabelLate4
import all T31.Certificates.LabelLate.LabelLate5
import all T31.Certificates.LabelLate.LabelLate6
import all T31.Certificates.LabelLate.LabelLate7
import all T31.Certificates.LabelLate.LabelLate8
import all T31.Certificates.LabelLate.LabelLate9
public import T31.LabelPlainBook
public import T31.LabelPilotBook
public import T31.LabelBulkBook

@[expose] public section

/-! The projection used by the search. Duplicate pilot checks on ordinary
labels and on ten compact mixtures are omitted from this list. -/
namespace T31.Labels.Book

def nearCodes := ordinaryCodes ++ pilotCodes ++ bulkCodes
def marked : Set (Rates × ℕ) :=
  {z | (z.1 = nearA ∧ z.2 ∈ nearCodes) ∨ (z.1 = edge1 ∧ z.2 ∈ extraCodes)}

theorem nearDeletes {s} (h : s ∈ nearCodes) : Deletes nearA s := by
  rcases List.mem_append.mp h with t | t
  · rcases List.mem_append.mp t with p | p
    · exact ordinaryDeletes p
    · exact pilotDeletes p
  · exact bulkDeletes t

theorem route {s} (h : s ∈ nearCodes ∨ s ∈ extraCodes) :
    ∃ p, (p,s) ∈ marked ∧ Deletes p s := by
  rcases h with m | m
  · exact ⟨nearA,.inl ⟨rfl,m⟩,nearDeletes m⟩
  · exact ⟨edge1,.inr ⟨rfl,m⟩,extraDeletes m⟩

theorem tables
    (n : ∃ p T, TableOK nearA p T) (e : ∃ p T, TableOK edge1 p T) :
    ∀ x ∈ marked, ∃ p T, TableOK x.1 p T := by
  intro x hx
  rcases hx with ⟨eq,_⟩ | ⟨eq,_⟩
  · rw [eq]; exact n
  · rw [eq]; exact e

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem lengths : ordinaryCodes.length = 1765 ∧ extraCodes.length = 2 ∧
    pilotCodes.length = 200 ∧ bulkCodes.length = 1219 := by decide +kernel
end T31.Labels.Book

-- The local theorem audit includes private lemmas.
