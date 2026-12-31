module
public import T31.Ring13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CaseGeometry Face Finset Rims Search.P
noncomputable section

/-- Each row of six groups of 162 rays can use different node addresses.
The two rim label sets can differ, and unused lanes need no geometric proof.
The extra two side debits are packed separately from the removed rim. -/
structure Page where
  geom : G.Geometry
  U : ℕ
  B : ℕ
  C : ℕ
  O : ℕ
  S : ℕ
  T : ℕ
  L : ℕ
  R : ℕ
  X : ℕ
  n : ℕ
  m : ℕ
  r : ℕ

namespace Page
variable (d : Page)
def passes :=
  (G.narrow 972 d.geom.f && G.narrow 972 d.geom.x && G.narrow 972 d.geom.y && G.narrow 972 d.geom.z) &&
  (G.narrow 162 d.O && G.narrow 972 d.L && G.narrow 972 d.R) &&
  (guarded d.U d.n && guarded d.B d.m && guarded d.C d.r) &&
  (G.env d.geom.y d.B d.L d.m && G.env d.geom.z d.C d.R d.r) &&
  G.proj d.geom d.U d.O d.L d.R d.X d.n

def geo (q i j k : ℕ) := Nat.blt q 972 && Fix.G13.test d.geom q i j k

def debit (q : ℕ) := money (G.get d.O (q%162)) + money (G.get d.S (q/162)) + money (G.get d.T (q/162))
def key (k q y : ℕ) := Nat.ble (y+G.get d.S (q/162)+G.get d.T (q/162))
  (G.get (block d.X k) (5-q/162)+G.H2)

theorem reduce {q k y : ℕ} (a : d.key k q y = true) :
    money y + d.debit q ≤ money (G.get (block d.X k) (5-q/162)) + money (G.get d.O (q%162)) := by
  rw [key,Nat.ble_eq,show G.H2=2*G.H by decide] at a
  have t : (y:ℝ)+G.get d.S (q/162)+G.get d.T (q/162) ≤
      G.get (block d.X k) (5-q/162)+(2:ℝ)*G.H := by exact_mod_cast a
  unfold debit money
  linarith only [t]

theorem bound (h : d.passes = true) {m n k q y : ℕ}
    (hm : m<d.m) (hn : n<d.r) (hk : k<d.n) (hq : q<972)
    (a : d.key k q y = true) :
    money y + d.debit q ≤
      money (G.get d.geom.f q) + line d.U k (G.get d.geom.x q) +
      line d.B m (G.get d.geom.y q) + line d.C n (G.get d.geom.z q) := by
  simp only [passes,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨f,x⟩,l⟩,r⟩,⟨⟨o,s⟩,t⟩⟩,⟨⟨u,b⟩,c⟩⟩,e,g⟩,p⟩ := h
  have P := proj p (small_of f) (small_of x) (small_of s) (small_of t) (small_of o) u hk hq
  have Y := rim e (small_of l) (small_of s) b hm hq
  have Z := rim g (small_of r) (small_of t) c hn hq
  linarith only [d.reduce a,P,Y,Z]

theorem credit (h : d.passes = true) {m n k q y : ℕ} {I J K : Branch} {a b c A B C D : ℝ}
    (hm : m<d.m) (hn : n<d.r) (hk : k<d.n) (hq : q<972) (t : d.key k q y = true)
    (u : Layer.Match d.U k I A) (v : Layer.Match d.B m J B) (w : Layer.Match d.C n K C)
    (side : D ≤ d.debit q + Fix.sc*(I.tr.v a+J.tr.v b+K.tr.v c)) :
    money y + (A+B+C+D) ≤ (Fix.G13.row d.geom q).total I J K a b c := by
  have o := d.bound h hm hn hk hq t
  have z := u.to_line (G.get d.geom.x q)
  have l := v.to_line (G.get d.geom.y q)
  have r := w.to_line (G.get d.geom.z q)
  simp only [Fix.G13.row,Fix.G13.Row.total]
  unfold money at o ⊢
  linarith only [o,z,l,r,side]
end Page
end
end T31.Words
