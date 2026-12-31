module
public import T31.Fees4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

open CaseGeometry Form
def nextR (Y : Config) (d : Data) (dr : ℕ) := chord Y (vtx d dr 1) (vtx d dr 2)
def lastR (Y : Config) (d : Data) (dr : ℕ) := chord Y (vtx d dr 2) (vtx d dr 0)
variable {Y : Config} {A : Faceted Y} {d : Data} {dr : ℕ}

theorem point_rev (F : Fees ℝ) (r u v : ℝ) (w : ℕ) :
    (point F r v u).cost w =
     F.offset - F.halfW * cosE r u v + F.u*T31.Face.Jet.dot.v v + F.v*T31.Face.Jet.dot.v u +
      F.z*detR r u v + measuredP w * (angOwn u v).v r := by
  unfold point TilePoint.cost
  dsimp only
  rw [cosE_swap r v u,rev_det r v u]
  exact congrArg (fun t => _ + measuredP w*t) (swap_ang ..)

theorem weight_ang (code : HasCode A d) (a : dr<174) :
    measuredP (at40 d.h (orient d dr 2)) = angRate d (thirdD d dr) := by
  have b : orient d dr 2 < 31 := by
    obtain ⟨l,r,_⟩ := code.flags (dr/2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one dr with e|e
    · simp only [orient,show Nat.mod dr 2 = 0 from e]
      exact l
    simp only [orient,show Nat.mod dr 2 = 1 from e]
    exact r
  have e : (vtx d dr 2).val = orient d dr 2 := Nat.mod_eq_of_lt b
  rw [(dart_values d dr Y).2,angRate,e]
  rfl

theorem point_rotate (f : Fees ℝ) (w : ℕ) (g : admissible Y) (d : Data) (dr : ℕ) :
    let i := (ends d (dr/2)).1
    let j := (ends d (dr/2)).2
    let k := thirdD d dr
    let x := product Y j k
    let y := product Y i k
    (point f (length Y d (dr/2)) (nextR Y d dr) (lastR Y d dr)).cost w =
      f.offset-f.halfW*corner Y i j k + f.u*(if dr%2=0 then x else y) +
      f.v*(if dr%2=0 then y else x) + f.z*detY Y i j k +
      measuredP w * angle (product Y i j) (product Y k i) (product Y k j) := by
  intro i j k x y
  have core (q : Fees ℝ) :
      q.offset - q.halfW * cosE (chord Y i j) (chord Y j k) (chord Y k i) +
      q.u*T31.Face.Jet.dot.v (chord Y j k) + q.v*T31.Face.Jet.dot.v (chord Y k i) +
      q.z * detR (chord Y i j) (chord Y j k) (chord Y k i) +
      measuredP w * (angOwn (chord Y j k) (chord Y k i)).v (chord Y i j) =
      q.offset-q.halfW*corner Y i j k + q.u*x + q.v*y + q.z*detY Y i j k +
      measuredP w * angle (product Y i j) (product Y k i) (product Y k j) := by
    have e : (angOwn (chord Y j k) (chord Y k i)).v (chord Y i j) =
       angle (product Y i j) (product Y k i) (product Y k j) := by
      change angle (T31.Face.Jet.dot.v _) (T31.Face.Jet.dot.v _) (T31.Face.Jet.dot.v _) = _
      rw [dot_real g,dot_real g,dot_real g,swap_prod Y j k,swap_ang]
    rw [e,detR_eq g,corner_eq,dot_real g,dot_real g,swap_prod Y k i]
  have alt : nextR Y d dr = if dr%2=0 then chord Y j k else chord Y k i := by
    rcases Nat.mod_two_eq_zero_or_one dr with a|a
    · simp only [nextR,vtx,orient,show Nat.mod dr 2 = 0 from a,a,if_true,k,thirdD];rfl
    simp only [nextR,vtx,orient,show Nat.mod dr 2 = 1 from a,a,one_ne_zero,if_false,k,thirdD]
    exact Labels.rev ..
  have alt' : lastR Y d dr = if dr%2=0 then chord Y k i else chord Y j k := by
    rcases Nat.mod_two_eq_zero_or_one dr with a|a
    · simp only [lastR,vtx,orient,show Nat.mod dr 2 = 0 from a,a,if_true,k,thirdD];rfl
    simp only [lastR,vtx,orient,show Nat.mod dr 2 = 1 from a,a,one_ne_zero,if_false,k,thirdD]
    exact Labels.rev ..
  rw [alt,alt']
  by_cases a : dr%2=0
  · simp only [a,if_true]
    exact core f
  simp only [if_neg a]
  rw [point_rev]
  have t := core ⟨f.offset,f.halfW,f.v,f.u,f.z⟩
  dsimp only at t
  rw [show length Y d (dr/2) = chord Y i j from rfl]
  linarith only [t]

end
end T31.One.Lane
