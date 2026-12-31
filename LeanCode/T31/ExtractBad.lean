module
meta import T31Reader
public import T31.Match

@[expose] public section
theorem pullL31 {u v : Nat} (h : Nat.lor u v = 0) : u=0 := (Nat.or_eq_zero_iff.mp h).1
theorem pullR31 {u v : Nat} (h : Nat.lor u v = 0) : v=0 := (Nat.or_eq_zero_iff.mp h).2
