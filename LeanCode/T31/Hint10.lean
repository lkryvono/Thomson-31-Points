module
public import T31.NodeBetaBlock10
@[expose] public section
namespace T31.Node
open Node10
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
noncomputable section

inductive Hint10 where
  | nil
  | node (n e : Nat) (c0 c1 c2 c3 c4 c5 c6 c7 : Hint10)

abbrev Runner10 := Tree3 → Tree1 → Tree1 → Tree1 → Nat → Bool

def finish10 (q : Nat) (u : Nat → Bool) := cond (Nat.beq q 0) true (u q)
def retry10 (s ok z n e m : Nat) (u : Nat → Bool) :=
  cond (Nat.beq n 0) (route10 s ok z m u)
    (Nat.ble n 1048576 && Node10.force s fun s =>
      Node10.force (accept10 s ok m) fun a =>
      Node10.pass9 a s && Node10.force (boosted s e n) fun t =>
      Node10.force (accept10 t ok m) fun b =>
      Node10.pass9 b t && Node10.force (residue10 m a b z) fun q => finish10 q u)

def down10 (v0 v1 v2 v3 v4 v5 v6 v7 : Runner10) (c0 c1 c2 c3 c4 c5 c6 c7 : Tree3)
    (x0 x1 y0 y1 z0 z1 : Tree1) (q : Nat) :=
  v0 c0 x0 y0 z0 (Node10.child q 0) && v1 c1 x0 y0 z1 (Node10.child q 4) &&
  v2 c2 x0 y1 z0 (Node10.child q 36) && v3 c3 x0 y1 z1 (Node10.child q 40) &&
  v4 c4 x1 y0 z0 (Node10.child q 324) && v5 c5 x1 y0 z1 (Node10.child q 328) &&
  v6 c6 x1 y1 z0 (Node10.child q 360) && v7 c7 x1 y1 z1 (Node10.child q 364)

def inner10 (l : Bool) (f : Node10.Face) (a0 a1 a2 : Way)
    (n e : Nat) (v0 v1 v2 v3 v4 v5 v6 v7 : Runner10) : Runner10 :=
  fun t => Tree3.rec (motive := fun _ => Tree1 → Tree1 → Tree1 → Nat → Bool)
    (fun _ _ _ m => Nat.beq m 0)
    (fun g ok dead c0 c1 c2 c3 c4 c5 c6 c7 _ _ _ _ _ _ _ _ x y z m =>
      Node10.force m fun m => cond (Nat.beq m 0) true
        (x.look fun rx x0 x1 => y.look fun ry y0 y1 => z.look fun rz z0 z1 =>
          retry10 (side3 l f g (get0 rx a0) (get1 ry a1) (get2 rz a2)) ok dead n e m
            (down10 v0 v1 v2 v3 v4 v5 v6 v7 c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 y0 y1 z0 z1))) t

def walkHint10 (l : Bool) (f : Node10.Face) (a0 a1 a2 : Way) (u : Hint10) : Runner10 :=
  Hint10.rec (motive := fun _ => Runner10) (walk l f a0 a1 a2)
    (fun n e _ _ _ _ _ _ _ _ => inner10 l f a0 a1 a2 n e) u

end
end T31.Node
