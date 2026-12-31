module
public import T31.Box13
@[expose] public section
noncomputable section
namespace G16.Deny
open G16.Speed

/-- All squared distances here have denominator 10^20. -/
def C : Nat := 28597500000000000000
structure Band where
  x : Nat
  l : Nat
  h : Nat
def band (q i : Nat) : Band :=
  ⟨field q 80 (3*i),field q 80 (3*i+1),field q 80 (3*i+2)⟩
def diff (a b c : Band) :=
  (a.h-a.x)*(2*C*(b.h+c.h)-(C*(a.x+a.l)+b.l*c.l)) +
  (a.x-a.l)*(C*(a.x+a.h)+b.h*c.h-2*C*(b.l+c.l))
def good (a : Band) := Nat.ble a.l a.x && Nat.ble a.x a.h
def test (a b c : Band) :=
  (good a && good b && good c) &&
  Nat.blt (2*C*(a.x*b.x+b.x*c.x+c.x*a.x)+diff a b c+diff b c a+diff c a b)
    (C*(a.x*a.x+b.x*b.x+c.x*c.x)+a.x*b.x*c.x)
def one (q : Nat) := test (band q 0) (band q 1) (band q 2)
def part (q : Nat) := field q 720
def run (q n : Nat) := Lanes.every (fun i => Core.Roof.value (part q i) one) n
abbrev Data := List (Nat × Nat)
def OK (d : Data) := (d.all fun x => run x.1 x.2) = true
theorem merge {a b : Data} (h : OK a) (g : OK b) : OK (a++b) := by
  unfold OK at *
  rw [List.all_append,h,g]
  rfl
end G16.Deny
end
