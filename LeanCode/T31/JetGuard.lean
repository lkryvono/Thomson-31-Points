module
public import T31.JetShape

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
abbrev Med (a : J) (f : Jet) (s : ℝ) := JE a f s (2^34) (2^34) 0
abbrev Wide (a : J) (f : Jet) (s : ℝ) := JE a f s (2^42) (2^42) 0
abbrev Long (a : J) (f : Jet) (s : ℝ) := JE a f s (2^50) (2^50) 0
abbrev Free (a : J) (f : Jet) (s : ℝ) := JE a f s (10^40) (10^40) (10^40)

structure GoodJet (a : Exp) (f : Model) (s : ℝ) : Prop where
  B : Long a.B f.B s
  w : Med a.w f.w s
  C : Free a.C f.C s
  a0 : Free a.a f.a s
  b0 : Free a.b f.b s
  z0 : Free a.z f.z s

variable {i : J} {j : Jet} {s : ℝ} {a b c : ℕ}

theorem JE.flip (u : JE i j s a b c) (k : Bool) (sm : a+b+c≤10^44 := by decide) :
    JE (sgJ k i) (flipJ k j) s a b c := by cases k;exact u;exact u.neg sm

theorem JE.relax (u : JE i j s a b c) (sm : a+b+c≤10^40 := by decide) : Free i j s :=
  ⟨u.x.weaken (by omega),u.v.weaken (by omega),u.k.weaken (by omega)⟩

theorem JE.dbl (u : JE i j s a b c) (sm : a+a+(b+b)+(c+c)≤10^44 := by decide) :
    JE (Cert.dbl i) (twiceJ j) s (a+a) (b+b) (c+c) := u.add u sm

theorem valid_full {t : ℕ} (b : Bool) (T : DenData t s)
    {B w m A x y z : J} {B' w' m' A' x' y' z' : Jet} (hb : Long B B' s) (hw : Med w w' s)
    (hm : Med m m' s) (ha : Med A A' s) (hx : Wide x x' s) (hy : Wide y y' s) (hz : Wide z z' s) :
    GoodJet (bodyI b t B w m A x y z) (body b B' w' m' A' x' y' z') s := by
  have mag := (fixed4 s).add (((hx.mul hx).add (hy.mul hy)).add (hz.mul hz))
  have C := (ha.add ((hm.mul mag).neg)).half
  have U := ((hm.mul hx).dbl).mul T.den
  have V := (((hm.mul hy).dbl).flip b).mul T.ri
  have Z := (((((hm.mul hz).dbl).dbl).flip b).mul T.ri).mul T.den
  exact ⟨hb,hw,C.relax,(U.add V.neg).relax,(U.add V).relax,Z.relax⟩

theorem valid_bare {B w : J} {B' w' : Jet} (hb : Long B B' s) (hw : Med w w' s) :
    GoodJet (bareI B w) (bare B' w') s := by
  have z := (fixed0 s).relax
  exact ⟨hb,hw,z,z,z,z⟩

theorem getE_good (d : Data) (dr l x y t : ℕ)
    (r : Slab (at40 d.kn l) (at40 d.kn (l+1)) x y s) (u : DenData t s) :
    GoodJet (getE d dr l x y t) (model d dr l) s := by
  rw [getE_model]
  have hb := (arcE r (rawB_ok d (dr/2))).flip (dr.testBit 0)
  have hw := arcE r (rawW_ok d d.w (dr/2))
  unfold model modelI
  dsimp only
  cases linked d (dr/2)
  · exact valid_bare hb hw
  exact valid_full _ u hb hw (arcE r (rawW_ok d d.m _)) (arcE r (rawW_ok d d.A _))
    (arcE r (rawT_ok d _ 0)) (arcE r (rawT_ok d _ 1)) (arcE r (rawT_ok d _ 2))

end
end T31.One.Lane.Fix
