module
public import T31.R6.Common
public import T31.Reduce31

@[expose] public section

namespace T31.Assembly
theorem statement (s : Plan) (degrees : P11) (count : P12)
    (prices : Prices s) (tables : Tables s) (search : SearchOK s) (route : Route s)
    (labels : LabelsOK s) (cover : Cover s) : Thomson31.Statement :=
  T31.from_classify (classify s T31.p3 degrees count T31.common_for_classify
    prices tables search route labels cover)
end T31.Assembly
