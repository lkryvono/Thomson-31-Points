module
public import T31.NodePrice10
public import T31.Walk10
@[expose] public section
namespace T31.Node
open Cert
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
noncomputable section

def accept10 (s g m : ℕ) := (Node10.acc (Node10.flags s) &&& g) &&& m
def miss10 (m a z : ℕ) := m ^^^ (m &&& (a ||| z))

theorem try_pass10 {m a : ℕ} (p : Node10.pass9 a m = true) : pass9 a m = true := p

theorem cover_simple {s g m z a : ℕ} (p : pass9 a s = true) (h : included9 (a ||| 0) g = true)
    (q : included m a (miss10 m a z) z 0 = true) :
    check9 m a (miss10 m a z) g z s 0 [] = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨q,h⟩,p⟩

theorem cover_left {a m z : ℕ} : included m a (miss10 m a z) z 0 = true := by
    apply Nat.beq_eq.mpr
    change m &&& (a ||| miss10 m a z ||| z ||| 0) = m
    apply Nat.eq_of_testBit_eq; intro n
    simp only [miss10,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
    cases m.testBit n <;> cases a.testBit n <;> cases z.testBit n <;> simp
theorem cover_right {g m raw : ℕ} : included9 ((raw &&& g &&& m) ||| 0) g = true := by
    let a := (raw &&& g) &&& m
    apply Nat.beq_eq.mpr
    change g &&& (a ||| 0) = a ||| 0
    apply Nat.eq_of_testBit_eq;intro n
    simp only [a,Nat.testBit_and,Nat.testBit_or]
    cases g.testBit n <;> simp
theorem cover10 {s g m z : ℕ} (p : Node10.pass9 (accept10 s g m) s = true) :
    check9 m (accept10 s g m) (miss10 m (accept10 s g m) z) g z s 0 [] = true :=
  cover_simple (try_pass10 p) (cover_right (raw:=Node10.acc (Node10.flags s))) cover_left

abbrev Rule3 := Addr → Node10.Geo → ℕ → ℕ → Prop
abbrev Rule1 := ℕ → ℕ → ℕ → Prop
inductive Checked1 (Q : Rule1) : ℕ → ℕ → Node10.Tree1 → Prop
  | none (l i) : Checked1 Q l i .nil
  | entry {l i r x y} (q : Q l i r) (a : Checked1 Q (l+1) (2*i+0) x)
      (b : Checked1 Q (l+1) (2*i+1) y) : Checked1 Q l i (.node r x y)

inductive Checked3 (P : Rule3) : Addr → Node10.Tree3 → Prop
  | none (r) : Checked3 P r .nil
  | entry {r : Addr} {g ok z c0 c1 c2 c3 c4 c5 c6 c7} (p : P r g ok z)
      (a0 : Checked3 P (r.sub 0 0 0) c0) (a1 : Checked3 P (r.sub 0 0 1) c1)
      (a2 : Checked3 P (r.sub 0 1 0) c2) (a3 : Checked3 P (r.sub 0 1 1) c3)
      (a4 : Checked3 P (r.sub 1 0 0) c4) (a5 : Checked3 P (r.sub 1 0 1) c5)
      (a6 : Checked3 P (r.sub 1 1 0) c6) (a7 : Checked3 P (r.sub 1 1 1) c7) :
      Checked3 P r (.node g ok z c0 c1 c2 c3 c4 c5 c6 c7)

structure Way10 where
  (long : Bool)
  (f : Node10.Face)
  (a b c : Node10.Way)
  (P : Rule3)
  (X Y Z : Rule1)

def Way10.amount (h : Way10) (g : Node10.Geo) (i j k : ℕ) :=
  Node10.side3 h.long h.f g (Node10.get0 i h.a) (Node10.get1 j h.b) (Node10.get2 k h.c)

def Way10.run (h : Way10) (t : Node10.Tree3) := Node10.walk h.long h.f h.a h.b h.c t

def Way10.Ready (h : Way10) (d : Data) (F : Surface) (T : ℝ) :=
  ∀ r g ok z i j k, h.P r g ok z → h.X r.l r.x i → h.Y r.l r.y j → h.Z r.l r.z k →
    AtMask ok (Paid10 d F T r (h.amount g i j k)) ∧ AxisBits d r z Dead

theorem guard10 {h : Way10} {d : Data} {F : Surface} {T : ℝ}
    (ready : h.Ready d F T) {r : Addr} {g ok z i j k m}
    (p : h.P r g ok z) (x : h.X r.l r.x i) (y : h.Y r.l r.y j) (w : h.Z r.l r.z k)
    (test : Node10.pass9 (accept10 (h.amount g i j k) ok m) (h.amount g i j k) = true) :
    Pending d F T r m (miss10 m (accept10 (h.amount g i j k) ok m) z) := by
  obtain ⟨u,v⟩ := ready _ _ _ _ _ _ _ p x y w
  exact check10_ok (cover10 test) u v (.inl rfl)

end
end T31.Node
