module
import all T31.Certificates.LabelnearA.LabelnearA
import all T31.Certificates.Labeledge.Labeledge1
public import T31.X3Route
public import T31.LabelAll
public import T31.R6.Reduce

@[expose] public section

namespace T31.Labels.Routing
open Assembly

def later : Lists := ⟨Book.extraCodes,Book.nearCodes⟩
theorem later_good : Good later :=
  ⟨fun _ h => Book.extraDeletes h,fun _ h => Book.nearDeletes h⟩

def plan (p : Plan) (first : List (List Plain.Cert)) := attach p (prepend first later)
theorem fullRoute (p : Plan) {first : List (List Plain.Cert)}
    (ok : ∀ l ∈ first, l.all (Plain.quick edge1Plain) = true) :
    Route (plan p first) :=
  route (prepend_good later_good ok) p

theorem fullLabels (p : Plan) (first : List (List Plain.Cert))
    (e : ∃ q T, TableOK edge1 q T) (n : ∃ q T, TableOK nearA q T) :
    LabelsOK (plan p first) :=
  labels p _ e n

/-- Only the prices, enumeration, end certificates, and supplied W31
batches remain inputs. Routing does not assume the size of the lists. -/
theorem statement (p : Plan) {first : List (List Plain.Cert)}
    (ok : ∀ l ∈ first, l.all (Plain.quick edge1Plain) = true)
    (e : ∃ q T, TableOK edge1 q T) (n : ∃ q T, TableOK nearA q T)
    (degrees : P11) (count : P12) (prices : Prices p) (tables : Tables p)
    (search : SearchOK (plan p first)) (cover : Cover p) : Thomson31.Statement :=
  Assembly.statement (plan p first) degrees count prices tables search
    (fullRoute p ok) (fullLabels p first e n) cover
end T31.Labels.Routing

-- The local theorem audit includes private lemmas.
