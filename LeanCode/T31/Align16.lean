module
public import T31.BorrowGate16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Axes.Source
open Lanes Speed Rims Outer Face
noncomputable section

variable {c : Source} {f : Bool} {g : Grid} {W : ℕ} {a : Tile} {b n T : ℕ} {cell : ℕ → ℕ}
theorem aligned (v : c.certified = true) (h : c.checked f g W cell a b n T = true)
    (q : c.checked f g W cell a 8 n T = true) (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<3) :
    let s := c.schema f W
    let x := row T i
    ∃ r : Branch, Line f a.N a.D W b x j r ∧ Line f a.N a.D W 8 x j r ∧
      ∀ w ∈ g.piece (cell j), P16.Fits r s.p (s.W x) (s.T x) (s.code x j) w := by
  rw [checked,Bool.and_eq_true] at h q
  have r := header_ok h.1 j hj i hi
  have z := all_true h.2 j hj
  have u := all_true q.2 j hj
  simp only [segment,Bool.and_eq_true] at z u
  have t := linear v z.1 (safe_read z.2 r)
  have p := linear v u.1 (safe_read u.2 r)
  refine ⟨_,t,p,?_⟩
  have pr : (c.schema f W).p = (c.outer.c c.L).price := by cases f <;> rfl
  intro x hx
  exact actual pr z.1 (bind hj r) hx

theorem paid (v : c.certified = true) (h : c.checked f g W cell a b n T = true)
    (q : c.checked f g W cell a 8 n T = true)
    (z : bank f W = true) (j : vAll a.N a.V = true)
    (e : lossCheck f a.N a.D W a.B 8 = true) (u : borrow a.N a.B b = true)
    (i : ℕ) (hi : i<n) (o : flag i (verdict f W a b n T)) {x y w : ℝ}
    (hx : x ∈ g.piece (cell 0)) (hy : y ∈ g.piece (cell 1)) (hw : w ∈ g.piece (cell 2))
    (p : contains a b x y w) : (c.schema f W).proves f (row T i) x y w := by
  obtain ⟨_,x0,p0,h0⟩ := aligned v h q i hi 0 (by decide)
  obtain ⟨_,x1,p1,h1⟩ := aligned v h q i hi 1 (by decide)
  obtain ⟨_,x2,p2,h2⟩ := aligned v h q i hi 2 (by decide)
  rw [checked,Bool.and_eq_true] at h
  have r : Inherited f a.N a.D W a.V a.B b n T i := ⟨h.1,z,j,u,e,hi,o⟩
  exact r.box x0 x1 x2 p0 p1 p2 p.1 p.2.1 p.2.2 (h0 x hx) (h1 y hy) (h2 w hw)
end
end T31.Axes.Source
