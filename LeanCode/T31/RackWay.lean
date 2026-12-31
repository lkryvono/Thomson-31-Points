module
public import T31.BuyGate
public import T31.Mapped13
public import T31.Issued13
@[expose] public section
noncomputable section
namespace G16.Zone
open Toll Production
inductive Rack where
  | leaf : List Target → Rack
  | split : Nat → Rack → Rack → Rack
namespace Rack
def flat : Rack → List Target
  | leaf q => q
  | split _ x y => x.flat ++ y.flat
def get : Rack → Nat → Option Target
  | leaf q,k => q[k]?
  | split m x y,k => bif Nat.blt k m then x.get k else y.get (Nat.sub k m)
theorem present {k : Nat} {t : Target} {x : Rack} (h : x.get k=some t) : t ∈ x.flat := by
  induction x generalizing k with
  | leaf q => exact List.mem_of_getElem? h
  | split m x y ih jh =>
    simp only [flat,List.mem_append]
    cases q : Nat.blt k m <;> simp only [get,q,cond_true,cond_false] at h
    · exact .inr (jh h)
    · exact .inl (ih h)
end Rack
def view (d : Issue) (a : Nat → Nat) : Roll := ⟨d.b,d.frames,a⟩
structure Entered (d : Issue) (s : Pane.Sheet) (a : Nat → Nat) (g : Rail) (t : Till) : Prop where
  sheet : d.s=s
  count : d.bins=t.K*t.K
  ready : Covered g (view d a) 0 (g.n*g.n)
  active : Scope (markedPages (view d a)) 0 d.frames
  billed : Scope (billTest t (view d a) d.a) 0 d.bins
end G16.Zone
end
