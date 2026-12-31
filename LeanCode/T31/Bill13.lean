module
public import T31.Sector13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed
noncomputable section

def lastGate (C D V F v : ℕ) :=
  Nat.ble (7*G.H) (4*(C+D)) &&
  Nat.ble (G.H+F) (G.bare C D+V) &&
  Nat.beq (Nat.div (Nat.sub (Nat.add (G.bare C D) V) (Nat.add G.H F)) 10) v

theorem natLast (C D V F v H : ℕ) (a : 7*H ≤ 4*(C+D))
    (b : H+F ≤ 4*(C+D)-7*H+V)
    (t : (4*(C+D)-7*H+V-(H+F))/10=v) : 10*v+F+8*H ≤ 4*(C+D)+V := by
  omega

theorem last_le {C D V F v : ℕ} (h : lastGate C D V F v = true) :
    10*(v:ℝ) + money F ≤ 4*(money C+money D) + money V := by
  simp only [lastGate,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  have x := natLast C D V F v G.H a b c
  have y : 10*(v:ℝ)+F+8*G.H ≤ 4*((C:ℝ)+D)+V := by exact_mod_cast x
  unfold money
  linarith only [y]

structure Word4 where
  N : ℕ
  M : ℕ
  W : ℕ
  Z : ℕ
  a : ℕ
  L : ℕ
  Sp : ℕ
  slots : ℕ
  tape : ℕ
  V : ℕ
  C : ℕ
  D : ℕ
  F : ℕ
  v : ℕ
  T : ℕ

namespace Word4
variable (w : Word4)
def check := thin w.N w.T w.M w.W w.Z w.a w.L w.Sp w.slots w.tape w.V && lastGate w.C w.D w.V w.F w.v

def cost (s : Sector) (b : ℕ) :=
  money w.C+money w.D+(w.a:ℝ)*s.R/3000000 + money (G.get w.Sp b)

theorem word_le (h : w.check = true) {b c d i : ℕ}
    (hb : b<48) (hc : c<48) (hd : d<48) (hi : i<48)
    {A B C D : Sector} (z : A.Δ+B.Δ+C.Δ+D.Δ=0)
    (u : Raw w.T w.W b c A.R A.Δ) (v : Raw w.T w.W c d B.R B.Δ)
    (s : Raw w.T w.W d i C.R C.Δ) (t : Raw w.T w.W i b D.R D.Δ) :
    10*(w.v:ℝ) + money w.F ≤ w.cost A b+w.cost B c+w.cost C d+w.cost D i := by
  rw [check,Bool.and_eq_true] at h
  have y := sectorSum h.1 hb hc hd hi z u v s t
  unfold cost
  linarith only [y,last_le h.2]
end Word4
end
end T31.Words
