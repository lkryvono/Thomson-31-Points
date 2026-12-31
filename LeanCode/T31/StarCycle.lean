module
meta import T31Reader
public import T31.StarWalk

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

def around (T : Target) (c : Nat) (f : Bool) (x : Nat) :=
  if f then T.turn c x else T.turn x c
structure Rotation (T : Target) : Prop where
  step : ∀ {c x}, T.adj c x → ∀ f, around T c f x<31 ∧ T.adj c (around T c f x) ∧
        around T c (!f) (around T c f x)=x
  pair : ∀ {c x y}, T.adj c x → T.adj c y → T.adj x y → ∀ f,
        y=around T c f x ∨ y=around T c (!f) x

def Cyclic (T : Target) (c : Nat) (u : Nat → Nat) :=
  Trail T c u ∧ ∃ f, ∀ j, j<T.deg c → around T c f (u j)=u ((j+1)%T.deg c)

namespace Trail
variable {T : Target} {c : Nat} {u : Nat → Nat} (p : Trail T c u)
include p

theorem onRim {j : Nat} (h : j<T.deg c) : T.adj c (u j) :=
  (p.rim _ (p.bound _ h)).mpr ⟨j,h,rfl⟩

theorem cyclic (hc : c<31) (law : Rotation T) : Cyclic T c u := by
  have height := (T.degrees _ hc).1
  obtain ⟨f,orient⟩ : ∃ f, u 1=around T c f (u 0) := by
    rcases law.pair (p.onRim (by omega : 0<T.deg c)) (p.onRim (by omega : 1<T.deg c))
      (p.consecutive 0 (by omega)) true with h|h
    · exact ⟨_,h⟩
    · exact ⟨_,h⟩
  have through (j : Nat) (h : j+1<T.deg c) : u (j+1)=around T c f (u j) := by
    induction j with
    | zero => exact orient
    | succ j ih =>
      have lt : j+1<T.deg c := by omega
      rcases law.pair (p.onRim lt) (p.onRim h) (p.consecutive _ h) f with b|b
      · exact b
      · have rev := (law.step (p.onRim (show j<T.deg c by omega)) f).2.2
        rw [←ih lt] at rev
        exact False.elim (p.distinct j (j+2) (by omega) h (b.trans rev).symm)
  refine ⟨p,f,?_⟩
  intro j hj
  by_cases q : j+1<T.deg c
  · rw [Nat.mod_eq_of_lt q,through j q]
  have next := law.step (p.onRim hj) f
  obtain ⟨l,hl,e⟩ := (p.rim _ next.1).mp next.2.1
  rw [show j+1=T.deg c by omega,Nat.mod_self]
  cases l with
  | zero => exact e
  | succ l =>
    rw [through l hl] at e
    have rev := next.2.2
    rw [e,(law.step (p.onRim (show l<T.deg c by omega)) f).2.2] at rev
    exact False.elim (p.distinct l j (by omega) hj rev)
end Trail
end
end T31.Search.Packed.Star
