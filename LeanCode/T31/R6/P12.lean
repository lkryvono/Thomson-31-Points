module
public import T31.R6.FacesT
public import T31.R6.FacesE

/-!
In the convex hull of a minimizer at most one vertex has eight neighbours.
-/

@[expose] public section
namespace T31
theorem eights31 : Assembly.P12 :=
  Rims.at_most_one Wide.E.continuous Wide.E.certified (by decide)
    Wide.T.continuous Wide.T.certified (by decide)
end T31
