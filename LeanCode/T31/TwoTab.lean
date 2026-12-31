module
public import T31.TwoChecks
@[expose] public section
namespace T31.Two
def tab (n : Nat) (f : Nat → Int) : List Int := (List.range n).map f
end T31.Two
