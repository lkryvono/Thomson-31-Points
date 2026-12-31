module
public import T31.Skip16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed
noncomputable section

/-- Each constructor corresponds to a Boolean gate. No geometry is required for
a purely structural split or for an interval rejected by support. -/
inductive Tree where
  | close
  | reject
  | fresh (data : Tile) (next : Tree)
  | split (children : ℕ → Tree)
  | sparse (m R I : ℕ) (next : Tree)

def Tree.check (f : Bool) (W : ℕ) : Tree → Tile → ℕ → ℕ → ℕ → Bool
  | .close,a,b,n,T => basics f W a b n T && Nat.beq (verdict f W a b n T) (F.high n)
  | .reject,a,b,_,_ => skip a b
  | .fresh t z,a,b,n,T => proper a t b && z.check f W t 8 n T
  | .split z,a,b,n,T => Nat.beq b 8 && every (fun k => (z k).check f W a k n T) 8
  | .sparse m U I z,a,b,n,T => basics f W a b n T &&
      routeOK n T (verdict f W a b n T) m U I && z.check f W a b m U

def Tree.inputs (s : Scheme) (f : Bool) (W : ℕ) (R : Region) :
    Tree → Tile → ℕ → ℕ → ℕ → Prop
  | .close,a,b,n,T => Rows s f W a b n T R
  | .reject,_,_,_,_ => True
  | .fresh t z,_,_,n,T => z.inputs s f W R t 8 n T
  | .split z,a,_,n,T => ∀ k<8, (z k).inputs s f W R a k n T
  | .sparse m U _ z,a,b,n,T => Rows s f W a b n T R ∧ z.inputs s f W R a b m U

theorem Tree.sound {s : Scheme} {R : Region} {f : Bool} {W T b n : ℕ} {a : Tile} {z : Tree}
    (i : z.inputs s f W R a b n T) (h : z.check f W a b n T = true) :
    covers s f a b n T R := by
  induction z generalizing a b n T with
  | close =>
    rw [Tree.check,Bool.and_eq_true] at h
    exact covers.done i h.1 h.2
  | reject =>
    rw [Tree.check] at h
    intro l hl r hr u hu v hv dom p
    exact (skip_sound p dom h).elim
  | fresh t z ih =>
    rw [Tree.check,Bool.and_eq_true] at h
    exact covers.map h.1 (ih i h.2)
  | split z ih =>
    rw [Tree.check,Bool.and_eq_true,Nat.beq_eq] at h
    rw [Tree.inputs] at i
    rw [h.1]
    exact covers.split (fun k hk => ih k (i k hk) (all_true h.2 k hk))
  | sparse m U I z ih =>
    rw [Tree.check,Bool.and_eq_true,Bool.and_eq_true] at h
    rw [Tree.inputs] at i
    exact covers.reduce i.1 h.1.1 h.1.2 (ih i.2 h.2)
end
end T31.Lanes
