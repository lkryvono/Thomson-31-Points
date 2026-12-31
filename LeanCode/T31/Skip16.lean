module
public import T31.TileSplit16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed
open Face (Δ Jet)
noncomputable section

def outside (G P : Fix.J) :=
  G.ok && P.ok && Nat.ble C P.i.l &&
  Nat.blt (Nat.mul 1143900 (Nat.sub G.i.h C)) (Nat.mul 714025 (Nat.sub P.i.l C))
def tooBig (q : Fix.Side) := Nat.blt 288230384651711744 q.r.i.l
def skip (a : Tile) (b : ℕ) :=
  let x := (strip a.N a.D b 0).a
  let y := (strip a.N a.D b 1).a
  let z := (strip a.N a.D b 2).a
  (tooBig x && tooBig y && tooBig z) ||
    outside (Fix.grams x y z) ((x.u.pp y.u).pp z.u)
variable {r u v : ℝ} {a : Tile} {b : ℕ}

theorem outside_sound {G P : Fix.J} {g p : ℝ} (h : outside G P = true)
    (hg : Fix.Mem G g) (hp : Fix.Mem P p) :
    4*g*(1-(0.845:ℝ)^2) < (0.845:ℝ)^2*p := by
  simp only [outside,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h
  obtain ⟨⟨⟨j,k⟩,e⟩,f⟩ := h
  have t : 1143900*(G.i.h-C) < 714025*(P.i.l-C) := f
  have a : (1143900:ℝ)*((G.i.h-C:ℕ):ℝ) < 714025*((P.i.l-C:ℕ):ℝ) := by exact_mod_cast t
  rw [Nat.cast_sub e] at a
  have b := (hg j).2
  have c := (hp k).1
  unfold Fix.v Fix.sc at b c
  linarith only [a,b,c,Fix.cast_ge G.i.h C]

theorem on_strip {a : Tile} {j : ℕ} (h : r ∈ span a.N b j) :
    Fix.Good (strip a.N a.D b j).a r := by
  exact Fix.Mem.side (show Fix.Mem (Fix.input ⟨at64 (pos a.N j (lowerIndex b j)) 0,
    at64 (pos a.N j (upperIndex b j)) 0⟩) r from fun _ => h)

theorem tooBig_sound {j : ℕ} (h : r ∈ span a.N b j) (q : tooBig (strip a.N a.D b j).a = true) :
    0.850 < r := by
  rw [tooBig,Nat.blt_eq] at q
  apply lt_of_lt_of_le _ h.1
  have z : 288230384651711745 ≤ at64 (pos a.N j (lowerIndex b j)) 0 := q
  exact lt_of_lt_of_le (by norm_num [Fix.v,Fix.sc,C] : 0.850 < Fix.v 288230384651711745) (Fix.mono z)

theorem skip_sound (p : contains a b r u v) (d : Face.P16.Domain r u v)
    (h : skip a b = true) : False := by
  simp only [skip,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with ⟨⟨x,y⟩,z⟩|q
  · rcases d.2.2.2.1 with h|h|h
    · exact (tooBig_sound p.1 x).not_ge h
    · exact (tooBig_sound p.2.1 y).not_ge h
    · exact (tooBig_sound p.2.2 z).not_ge h
  · have x := on_strip (a:=a) p.1
    have y := on_strip (a:=a) p.2.1
    have z := on_strip (a:=a) p.2.2
    exact (outside_sound q (x.grams y z) ((x.len.pp y.len).pp z.len)).not_ge
      (Face.P16.support_cut (by norm_num : (0.845:ℝ)^2<1) d.2.2.2.2)

end
end T31.Lanes
