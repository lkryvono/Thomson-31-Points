module
public import T31.Hint11
@[expose] public section
noncomputable section
namespace T31.Node.Red
open T31.One Lane Lane.Fix Cert T31.Face Est Record Node10
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {d : Data} {lib : Tables} {rows pay : ℕ → ℕ} {u : ℕ → TreeU} {r : Rail}
variable {f a b c i j k hm goal : ℕ} {odd long : Bool} {x y z : Edge}
def betaTrial (d : Data) (geo : ℕ → ℕ → ℕ → Tree3) (f hm goal : ℕ) (long : Bool) (tgt : ℤ)
    (tip : Tip d) (a b c i j k : ℕ) (odd : Bool) (x y z : Edge) :=
  let v := fc hm goal x y z
  let m := roots x.r.extent y.r.extent z.r.extent i j k
  Nat.beq m 0 || (planBool d f a b c v x.shift y.shift z.shift tgt &&
    tip.check ⟨0,i,j,k⟩ (geo i j k) &&
    walkHint10 long v (way x.rev odd) (way y.rev odd) (way z.rev odd)
      tip.hint (geo i j k) (x.r.tree i) (y.r.tree j) (z.r.tree k) m)
variable {geo : ℕ → ℕ → ℕ → Tree3} {tgt : ℤ}
theorem betaTrial_ok (G : Universal11 d geo) (X : Placed d rows f a long x)
    (Y : Placed d rows f b long y) (Z : Placed d rows f c long z)
    (ij : i≤j) (jk : j≤k) (bd : k<3)
    {tip : Tip d} (h : betaTrial d geo f hm goal long tgt tip a b c i j k odd x y z = true) :
    Root10 d (price10 d f a b c odd) (tgt/scale) x.r.extent y.r.extent z.r.extent i j k := by
  simp only [betaTrial,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with q|⟨⟨p,v⟩,w⟩
  · exact empty_root10 q
  exact root10 (walkHint10_ok (p:=case10 f a b c odd long (fc hm goal x y z)
      (way x.rev odd) (way y.rev odd) (way z.rev odd) x.shift y.shift z.shift)
    (plan10_ok p odd long (way x.rev odd) (way y.rev odd) (way z.rev odd))
    (hint_ok (G i j k ij jk bd) v)
    (X.axis pos0 i (by omega) odd) (Y.axis pos1 j (by omega) odd)
    (Z.axis pos2 k bd odd) w)
end T31.Node.Red
end
