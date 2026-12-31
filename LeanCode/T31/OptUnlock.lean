module
meta import T31Reader
public import T31.OptQ

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

def splitCheck (m : Method) (t : Tables31) (b : Size31) (d : Data31) (a : Advice)
    (out : Nat → Nat) (code : Nat) (s : Run31) :=
  (Star.billEnd t b d s ||| payExcept m t a s out) ||| checkRows m a s out code

def CoversQ (m : Method) (Ω : Family) (a : Advice) (out : Nat → Nat) (code : Nat) :=
  ∀ k, ExitAt m a out k → ∀ T v, Ω T v → QSub a code k T → False

variable {m : Method} {t : Tables31} {Ω : Family} {b : Size31} {d : Data31} {a : Advice}
    {out : Nat → Nat} {code n i : Nat}

theorem searchLeaving (atlas : Atlas t Ω)
    (prices : ∀ T v, Ω T v → Proper T t v → Star.Rotation T ∧ Star.PriceOK t T b d)
    (faces : ∀ T v, Ω T v → Proper T t v → obligation t a T)
    (header : ReadyHeader d.root)
    (ok : splitCheck m t b d a out code (levels31 t d b.levels)=0)
    (edge : CoversQ m Ω a out code) :
    ¬ Models t Ω (rawRow d.root) :=
  Star.searchExclusion atlas prices header (leftZero (leftZero ok))
    (clearByQ faces (rightZero (leftZero ok)) (rightZero ok) edge)

theorem forestLeaving (atlas : Atlas t Ω)
    (prices : ∀ T v, Ω T v → Proper T t v → Star.Rotation T ∧ Star.PriceOK t T b d)
    (faces : ∀ T v, Ω T v → Proper T t v → obligation t a T)
    (header : ReadyHeader d.root)
    (ok : splitCheck m t b d a out code (fanEnd n t b d)=0)
    (edge : CoversQ m Ω a out code) (hi : i<n) :
    ¬ Models t Ω (fanRow n d.root i) :=
  Star.forestExclusion atlas prices header (leftZero (leftZero ok))
    (clearByQ faces (rightZero (leftZero ok)) (rightZero ok) edge) hi

end
end T31.Search.Packed.Wild
