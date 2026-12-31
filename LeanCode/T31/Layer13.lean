module
public import T31.Radial13
public import T31.Face13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CAP Lanes Fix.G13
open Face (Branch Interval)
noncomputable section

structure Layer where
  geom : G.Geometry
  U : ℕ
  B : ℕ
  O : ℕ
  S : ℕ
  L : ℕ
  R : ℕ
  X : ℕ
  T : ℕ

namespace Layer
variable (d : Layer)

def sizes :=
  G.narrow 972 d.geom.f && G.narrow 972 d.geom.x && G.narrow 972 d.geom.y && G.narrow 972 d.geom.z &&
  G.narrow 162 d.O && G.narrow 3 d.S && guarded d.B 3 && guarded d.U 7 &&
  (List.range 7).all (fun k => G.narrow 2304 (G.mat d.T k))
def passes :=
  d.sizes && G.rimOK d.geom d.B d.L d.R && G.proj d.geom d.U d.O d.L d.R d.X 7 &&
    G.radial d.X (G.six d.S) d.T 7

def atSide (q : ℕ) :=
  money (G.get d.O (q%162)) + (money (G.get d.S (j (q/162))) + money (G.get d.S (l (q/162))))

theorem projection (h : d.passes = true) {m n k q : ℕ}
    (hm : m<3) (hn : n<3) (hk : k<7) (hq : q<972) :
    price (G.mat d.T k) 36 36 + d.atSide q ≤
      money (G.get d.geom.f q) + line d.U k (G.get d.geom.x q) +
      line d.B m (G.get d.geom.y q) + line d.B n (G.get d.geom.z q) := by
  simp only [passes,sizes,G.rimOK,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,x⟩,y⟩,z⟩,o⟩,s⟩,b⟩,u⟩,t⟩,⟨⟨a,c⟩,e⟩,g⟩,p⟩,r⟩ := h
  have P := proj p (small_of f) (small_of x) (small_of a) (small_of c) (small_of o) u hk hq
  have Q := radial r hk (readProj p hk).1 (small_of s) (small_of (t _ hk)) (by omega : q/162<6)
  have Y := rim e (small_of y) (small_of a) b hm hq
  have Z := rim g (small_of z) (small_of c) b hn hq
  unfold atSide
  linarith only [P,Q,Y,Z]

structure Match (W t : ℕ) (I : Branch) (cost : ℝ) : Prop where
  coef : (G.slope W t:ℝ)/10000000 = I.w
  const : money (G.bias W t) ≤ -cost

theorem Match.to_line {W t : ℕ} {I : Branch} {cost : ℝ} (m : Match W t I cost) (x : ℕ) :
    line W t x ≤ I.w*x-cost := by
  rw [line,m.coef,sub_eq_add_neg]
  exact add_le_add le_rfl m.const

theorem credit (h : d.passes = true) {m n k q : ℕ} {I J K : Branch} {a b c A B C D : ℝ}
    (hm : m<3) (hn : n<3) (hk : k<7) (hq : q<972)
    (u : Match d.U k I A) (v : Match d.B m J B) (w : Match d.B n K C)
    (side : D ≤ d.atSide q + Fix.sc*(I.tr.v a+J.tr.v b+K.tr.v c)) :
    price (G.mat d.T k) 36 36 + (A+B+C+D) ≤ (row d.geom q).total I J K a b c := by
  have y := d.projection h hm hn hk hq
  have z := u.to_line (G.get d.geom.x q)
  have l := v.to_line (G.get d.geom.y q)
  have r := w.to_line (G.get d.geom.z q)
  simp only [row,Row.total]
  unfold money at y
  linarith only [y,z,l,r,side]
end Layer
end
end T31.Words
