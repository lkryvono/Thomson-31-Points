module
meta import T31Reader
public import T31.Forced

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Packed

variable {T : Target} {t : Tables31} {d : Edit} {i n g j : Nat} {u : Sweep}

theorem afterLab (d : Edit) (t : Tables31) (u : Sweep) (g : Nat) :
    (d.advance t u g).lab g = u.lab g ||| d.need t u g := by
  simp only [Edit.advance,if_true]

namespace StageOK
variable (p : InputPass d t T i n) (s : StageOK d t T i n g u) (lo : 4≤g) (hg : g≤7)
include p s lo hg

theorem shrink (hj : j<32) (rem : bit (d.advance t u g).rem i j=true) :
    bit u.rem i j=true := ((cutBit _ _ _ _).mp rem).1

theorem limit (hj : j<32) (rem : bit (d.advance t u g).rem i j=true)
    (top : bit (d.advance t u g).top i j=true) : T.deg j ≤ g-1 := by
  let z := d.advance t u g
  have act : bit (cut u.top (over d.w (ones31 d.w * classCount t g)
      (count d.w (z.lab g)))) i j=true := by
    unfold z
    rw [afterLab]
    exact top
  rw [cutBit,Bool.eq_false_iff,Ne,roomBit p.profile.prof p.hi hj] at act
  have prev := s.bound _ hj (s.shrink p lo hg hj rem) act.1
  by_cases q : T.deg j=g
  · have m := s.relabel p lo hg
    obtain ⟨jn,_,unset⟩ := (m.pending j hj).mp rem
    rw [q] at unset
    have le := Nat.lt_of_lt_of_le jn p.small
    exact False.elim (act.2 ((m.sound p.small lo hg).space p.profile le q unset))
  omega

theorem safe (hj : j<31) : bit (d.advance t u g).bad i j=false := by
  have j32 : j<32 := by omega
  have m := (s.relabel p lo hg).sound p.small lo hg
  have bound := m.within p.profile lo (by omega)
  rw [afterLab] at bound
  unfold Edit.advance
  dsimp only
  rw [Bool.eq_false_iff,Ne,orBit,spentBit p.profile.prof p.hi j32]
  rintro (e|e)
  · split at e
    next small =>
      rcases (orBit _ _ _ _).mp e with e|e
      · rw [s.clear _ hj] at e
        contradiction
      obtain ⟨ad,over⟩ := (andBit _ _ _ _).mp e
      obtain ⟨le,eq⟩ := s.forced p lo hg j32 ad
      have := p.upper j le (g+1) (by omega) (by omega) over
      omega
    next =>
      rw [s.clear _ hj] at e
      contradiction
  · omega

theorem advance : StageOK d t T i n (g-1) (d.advance t u g) :=
  ⟨s.relabel p lo hg,
    fun j hj rem => s.original j hj (s.shrink p lo hg hj rem),
    fun _ hj rem top => s.limit p lo hg hj rem top,fun _ hj => s.safe p lo hg hj⟩

end StageOK

theorem InputPass.finish (p : InputPass d t T i n) : StageOK d t T i n 3 (d.finish t) := by
  have a := (StageOK.start p).advance p (by decide) (by decide)
  have b := a.advance p (by decide) (by decide)
  have c := b.advance p (by decide) (by decide)
  exact c.advance p (by decide) (by decide)

theorem InputPass.clearFinal (p : InputPass d t T i n) (hj : j<31) :
    bit ((d.finish t).bad ||| ((d.finish t).rem &&& (d.finish t).top)) i j=false := by
  have j32 : j<32 := by omega
  rw [Bool.eq_false_iff,Ne,orBit,andBit,p.finish.clear j hj]
  rintro (h|⟨rem,top⟩)
  · contradiction
  have := p.finish.bound _ j32 rem top
  have := (T.degrees _ hj).1
  omega

end T31.Search.Packed
