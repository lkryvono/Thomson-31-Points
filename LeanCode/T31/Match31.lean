module
public import T31.Fast17
public import T31.Roof13

@[expose] public section
namespace T31
theorem Sorted.Roof.stitch (r : Sorted.Roof) (k n m : ℕ) (u : k+n=m)
    (e : r.group 0 k = true) (h : r.group k n = true) :
    r.group 0 m = true := u ▸ r.append e h
theorem Slip.Index.stitch (r : Slip.Index) (d k n m : ℕ) (u : k+n=m)
    (e : r.group d 0 k = true) (h : r.group d k n = true) :
    r.group d 0 m = true := u ▸ r.append e h
end T31

-- The local theorem audit includes private lemmas.
