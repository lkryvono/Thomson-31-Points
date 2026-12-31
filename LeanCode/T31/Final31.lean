module
public import T31.Pilot.G2Done71
public import T31.AllBills8

/-!
# The theorem for 31 points

`final31` is the main theorem in the notation of the library. The search over all triangulations
(`Sealed71.component` in `T31.Pilot.G2Done71`) reduces it to a statement about boxes of edge lengths,
and the checks of all boxes (`Settlement8.paid` in `T31.AllBills8`) prove this statement.

The proof is described in the note `AnalyticArguments/analytic_arguments.pdf`. Section 2 of the note has a
table of the main statements with their Lean names.
-/

public section
namespace T31.Solve
theorem final31 : Thomson31.Statement := Sealed71.component T31.Settlement8.paid
end T31.Solve
end
