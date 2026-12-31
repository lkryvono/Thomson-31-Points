module
meta import T31Reader
public import T31.Stage

@[expose] public section
theorem inline31 (f : Nat → Nat → State31) (z : State31) (a b m : Nat) (p : z=f a m) (q : a=b) :
    z=f b m := q ▸ p
