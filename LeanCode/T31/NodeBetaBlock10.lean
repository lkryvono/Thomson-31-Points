module
public import T31.NodePlan10
@[expose] public section
namespace T31.Node
open Cert
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

def residue10 (m a b z : ℕ) := m ^^^ (m &&& (a ||| b ||| z))

theorem residue10_cover {m a b z : ℕ} : included m a (residue10 m a b z) z b = true := by
  apply Nat.beq_eq.mpr
  change m &&& (a ||| residue10 m a b z ||| z ||| b) = m
  apply Nat.eq_of_testBit_eq; intro n
  simp only [residue10,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
  cases m.testBit n <;> cases a.testBit n <;> cases z.testBit n <;> cases b.testBit n <;> simp

theorem plain_mask10 {d : Data} {F : Surface} {T : ℝ} {r : Addr} {s g a : ℕ}
    (h : AtMask g (Paid10 d F T r s)) (l : included9 a g = true)
    (test : Node10.pass9 a s = true) : Safe d F T r a := by
  intro i j k hi hj hk b
  have u : bit g i j k := included9_ok l b
  exact paid10 (height:=0) (h i j k hi hj hk u) (Or.inl rfl)
    fun _ _ _ a b' c => zero9_ok (pass9_ok (try_pass10 test) hi hj hk b a b' c) _

theorem boost_cover10 {d : Data} {F : Surface} {T : ℝ} {r : Addr} {s g a b z m n e : ℕ}
    (st : Room10 s) (et : Heights10 e) (cap : n ≤ 2^20)
    (h : AtMask g (Paid10 d F T r s)) (dz : AxisBits d r z Dead)
    (p : AtMask g (CheckHeight d r (65536*e)))
    (l : included9 a g = true) (q : included9 b g = true)
    (test : Node10.pass9 a s = true) (test' : Node10.pass9 b (boosted s e n) = true) :
    Pending d F T r m (residue10 m a b z) := by
  intro rest
  refine combine residue10_cover (plain_mask10 h l test) rest ?_ (boost_guard st et cap h p q test')
  intro i j k u v w y
  exact dead_safe supportOK (dz i j k u v w y) F T

theorem accept_sub10 (s g m : ℕ) : included9 (accept10 s g m) g = true := by
  have t := cover_right (raw:=Node10.acc (Node10.flags s)) (m:=m) (g:=g)
  rw [Nat.or_zero] at t
  exact t

def GeoBoost10 (d : Data) (r : Addr) (g : Node10.Geo) (ok z e : ℕ) :=
  GeoSpec10 d r g ok z ∧ Heights10 e ∧ AtMask ok (CheckHeight d r (65536*e))

theorem Plan10.boost {d : Data} {T : ℝ} {p : Plan10} (v : p.Valid d T)
    {r : Addr} {g ok z x y w m e n}
    (P : GeoBoost10 d r g ok z e) (X : (p.route d).X r.l r.x x) (Y : (p.route d).Y r.l r.y y)
    (Z : (p.route d).Z r.l r.z w) (cap : n ≤ 2^20)
    (t1 : Node10.pass9 (accept10 ((p.route d).amount g x y w) ok m) ((p.route d).amount g x y w) = true)
    (t2 : Node10.pass9 (accept10 (boosted ((p.route d).amount g x y w) e n) ok m)
      (boosted ((p.route d).amount g x y w) e n) = true) :
    let s := (p.route d).amount g x y w
    Pending d (p.F d) T r m (residue10 m (accept10 s ok m) (accept10 (boosted s e n) ok m) z) := by
  obtain ⟨st,h,dz⟩ := p.joint d T v P.1 X Y Z
  exact boost_cover10 st P.2.1 cap h dz P.2.2 (accept_sub10 ..) (accept_sub10 ..) t1 t2

end
end T31.Node
