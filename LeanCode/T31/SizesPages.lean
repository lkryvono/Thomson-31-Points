module
public import T31.Sizes128

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

def confirm : List Cert.Face → List B4.Extra → Bool
  | [],[] => true
  | f::fs,x::xs => checkWidth f.cp.nl x.g && confirm fs xs
  | _,_ => false

theorem confirm_cons {f : Cert.Face} {x : B4.Extra} {fs : List Cert.Face} {xs : List B4.Extra}
    (a : checkWidth f.cp.nl x.g = true) (b : confirm fs xs = true) :
    confirm (f::fs) (x::xs) = true := Cert.join a b

theorem page_width {f : Cert.Face} {x : B4.Extra} {fs : List Cert.Face} {xs : List B4.Extra}
    {i : ℕ} (a : confirm fs xs = true) (b : fs[i]? = some f) (c : xs[i]? = some x) :
    Enough f.cp x.g := by
  induction fs generalizing xs i with
  | nil => simp at b
  | cons g gs ih =>
    cases xs with
    | nil => simp at c
    | cons y ys =>
      rw [confirm,Bool.and_eq_true] at a
      cases i with
      | zero =>
        simp at b c
        subst f x
        exact enough a.1
      | succ i =>
        exact ih a.2 b c

end
end T31.One.Lane.Block
