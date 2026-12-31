module
public import T31.R6.Fetch
public import T31.Cuboid16

@[expose] public section
namespace T31.Rims
open Face Speed Plan
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
noncomputable section

theorem dot_lt {r : ℝ} (p : 0.5 ≤ r) (q : r ≤ 1.1) : (Jet.dot.v r)^2 < 1 := by
  change (1-r^2/2)^2 < 1
  have t : 0 < 1-r^2/2 := by nlinarith
  nlinarith [mul_pos (by nlinarith : 0 < r^2/2) (by linarith : 0 < 2-r^2/2)]
theorem dec_lt {a b : ℤ} (h : a < b) : dec a < dec b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) P16.pos
theorem dec_le {a b : ℤ} (h : a ≤ b) : dec a ≤ dec b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) P16.pos.le

variable {D : Plan} {s : Spec}

namespace Atom
variable {a : Atom}
theorem small (ok : a.pass D = true) : 0.5 ≤ dec a.row ∧ dec a.row ≤ 1.1 := by
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq] at ok
  have x := dec_le ok.1.1.1.1
  have y := dec_le ok.1.1.1.2
  norm_num [dec,P16.S] at x y ⊢
  exact ⟨x,y⟩
theorem row_eq : dec a.row = Fast.atX a.pt := numeral _
attribute [local irreducible] Rates.line
theorem cache (p : Rates) (k : Key) (h : equal k (Fast.key p k.i k.R) = true) :
    k = Fast.key p k.i k.R := by
  cases k
  simp only [equal,Fast.key,Bool.and_eq_true,Nat.beq_eq] at h
  simp only [Fast.key,Key.mk.injEq,true_and]
  exact ⟨h.1.1,h.1.2,h.2⟩
theorem accurate (h : D.Ready) (hs : s.Valid D.p) (ok : a.pass D = true) :
    Fast.Fits D.p a.pt s (D.axis s a.z) := by
  obtain ⟨x,y⟩ := small ok
  simp only [pass,Bool.and_eq_true] at ok
  have hp := h.raw
  have u := Outer.Table.hit hp (i:=a.input) (by change 0<dec a.row;linarith) ok.1.1.2
  have v := RP.below_ok (node_ok (Wide.all5_get (Wide.all5_get ok.1.2 hs.1.1) hs.2.1))
  simp only [input,entry,row,loc,numeral] at u v x y
  refine ⟨?_,⟨rfl,u.φ,u.β,u.μ⟩,dot_lt x y,?_⟩
  · exact cache D.p a.pt ok.2
  · change _ ≤ P16.S * (1/P16.S*(D.poly s.a s.x a.z).atR (Fast.atX a.pt))
    rw [← mul_assoc,mul_one_div,div_self P16.pos.ne',one_mul]
    change (s.transfer a.pt.R:ℝ) ≤ (D.poly s.a s.x a.z).atR (dec (num (at64 a.pt.i 0))) at v
    rw [numeral] at v;exact v
end Atom

namespace Bank
variable {B : Bank} {b : Span}
structure Sound (B : Bank) (D : Plan) (b : Span) : Prop where
  lo : (B.left b).pass D = true
  hi : (B.right b).pass D = true
  same : B.zone b = (B.right b).z
  lt : B.x b < B.y b
  test : D.t.multi D.L (B.zone b) (B.band b) b.cuts = true
  bend : D.bend (B.zone b) (B.x b) (B.y b) (num (at64 b.cell 7)) = true
theorem Valid.good (v : B.Valid D) {j : ℕ} (hj : j<B.nb) : B.Sound D (B.b j) := by
  have k := v.span j (by omega) hj
  simp only [line,rail,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨⟨i,j⟩,z⟩,l⟩,t⟩,u⟩ := k
  exact ⟨v.atom _ (by omega) i,v.atom _ (by omega) j,z,l,t,u⟩

def slab (B : Bank) (b : Span) : Fix.Block :=
  ⟨b.cell,Fix.side (Fix.input ⟨(B.left b).loc,(B.right b).loc⟩)⟩
namespace Sound
variable (q : B.Sound D b)
def I : Interval := ⟨dec (B.x b),dec (B.y b),dec_lt q.lt⟩
include q
theorem near {r : ℝ} (i : r ∈ q.I.pts) : 0.5 ≤ r ∧ r ≤ 1.1 :=
  ⟨(Atom.small q.lo).1.trans i.1,i.2.trans (Atom.small q.hi).2⟩
theorem bound (h : D.Ready) (hs : s.Valid D.p) :
    Fix.Bound (B.slab b) (D.axis s (B.zone b)) q.I := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  · intro r hr
    apply Fix.Mem.side
    intro _
    change Fix.v (B.left b).loc ≤ r ∧ r ≤ Fix.v (B.right b).loc
    simpa only [I,x,y,Atom.row,numeral,Interval.pts,Set.mem_Icc] using hr
  · intro r i;linarith only [(q.near i).1]
  · intro r i;exact dot_lt (q.near i).1 (q.near i).2
  · intro r i;exact D.regular _ _ (by linarith only [(q.near i).1])
  · intro r i
    have t := Outer.Table.rails h.raw q.test (by linarith only [(q.near i).1] : 0<r) i.1 i.2
    have k := RP.above_ok (strip_ok (Wide.all5_get (Wide.all5_get q.bend hs.1.1) hs.2.1) i.1 i.2)
    have f := (le_div_iff₀ P16.pos).mpr (show (1/P16.S*(D.poly s.a s.x (B.zone b)).d.d.atR r)*P16.S
        ≤ (num (at64 b.cell 7):ℝ) by field_simp [P16.pos.ne'];exact k)
    change _ ≤ dec (num (at64 b.cell 7)) at f
    simp only [band,numeral] at t f
    exact ⟨fun _ => t.φ,fun _ => t.β,fun _ => t.μ,fun _ => t.μ2,fun _ => f,
      fun _ => t.β0,fun _ => t.μ0⟩
  · exact (numeral _).symm
  · exact (numeral _).symm
end Sound
end Bank
end
end T31.Rims
