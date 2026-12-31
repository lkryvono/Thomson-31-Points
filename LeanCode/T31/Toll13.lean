module
public import T31.Pane13
@[expose] public section
noncomputable section
namespace G16.Toll
open Speed Core.Roof

structure Mat where
  length : Nat
  d : Nat
  T : Nat → Nat → Nat
structure Debit where
  X : Nat
  P : Nat → Nat
  Q : Nat → Nat

def Mat.narrow (a : Mat) :=
  Lanes.every (fun p => Lanes.every (fun q => G.narrow (6*a.length) (a.T p q)) a.d) a.d
def Debit.ready (w : Debit) (a : Mat) :=
  G.narrow (6*a.length) w.X && Lanes.every (fun p =>
    G.narrow (6*a.length) (w.P p) && G.narrow (6*a.length) (w.Q p)) a.d
def Debit.charge (w : Debit) (a : Mat) :=
  value (w.X + G.H2*G.ones (6*a.length)) fun x =>
  Lanes.every (fun p => value (w.P p) fun y =>
    Lanes.every (fun q => G.allGE (6*a.length) x (a.T p q+y+w.Q q)) a.d) a.d
def Debit.pay (w : Debit) (a : Mat) := w.ready a && w.charge a
def Good (m : Mat) (v : Nat → Debit) (l u : Nat) :=
  ∀ i, l ≤ i → i < u → (v i).pay m = true
def sectionD (a : Mat) (f : Nat → Debit) (l n : Nat) :=
  Lanes.every (fun i => (f (l+i)).pay a) n
theorem extract {a : Mat} {f : Nat → Debit} (l n u : Nat) (e : l+n=u)
    (h : sectionD a f l n = true) : Good a f l u := by
  intro i x y
  subst u
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sectionD,Lanes.every,Bool.and_eq_true] at h
    by_cases b : i < l+n
    · exact ih h.1 b
    · rw [show i=l+n by omega];exact h.2
theorem merge {a : Mat} {f : Nat → Debit} {l u : Nat} (m : Nat) (x : Good a f l m)
    (y : Good a f m u) : Good a f l u := by
  intro j b e
  by_cases h : j<m
  · exact x _ b h
  · exact y _ (by omega) e
end G16.Toll
end
