module
public import T31.R6.Fetch

@[expose] public section
namespace T31.Rims
open Face
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
/-- Knot 384 is shared with the padding zone, knot 576 with the long zone.
The physical point at the latter belongs to the left interval. -/
def grid (j : ℕ) : ℕ :=
  if Nat.ble j 384 then Nat.add 5190000000 (Nat.mul 5937500 j)
  else if Nat.ble j 576 then Nat.add 7470000000 (Nat.mul 5468750 (Nat.sub j 384))
  else Nat.add 8520000000 (Nat.mul 5477500 (Nat.sub j 576))
def pitch (e : ℕ) := 2^e
structure Block where
  x : ℕ
  y : ℕ
  z : ℕ
def bit (a : Bool) : ℕ := if a then 1 else 0
def bits (a b c : Bool) := bit a + 2 * bit b + 4 * bit c
def cut (e x : ℕ) (a : Bool) := if a then x+pitch e else x
def Block.sub (q : Block) (e : ℕ) (a b c : Bool) :=
  Block.mk (cut e q.x a) (cut e q.y b) (cut e q.z c)
def root (i : ℕ) := Block.mk (64*(i/225)) (64*((i/15)%15)) (64*(i%15))
def clash (e x y : ℕ) := Nat.ble (grid (y+pitch e)) (grid x) && Nat.blt 5190000000 (grid x)
def Block.empty (q : Block) (e : ℕ) :=
  Nat.ble 8520000000 (grid q.x) || clash e q.x q.y || clash e q.y q.z
noncomputable section
def atG (j : ℕ) := dec (grid j)
structure In (e j : ℕ) (r : ℝ) : Prop where
  lo : atG j ≤ r
  hi : r ≤ atG (j+pitch e)
  strict : 5190000000 < grid j → atG j < r
structure On (q : Block) (e : ℕ) (r u v : ℝ) : Prop where
  a : In e q.x r
  b : In e q.y u
  c : In e q.z v
  dom : P16.Domain r u v
  ru : r ≤ u
  uv : u ≤ v

variable {e i j : ℕ} {r u v : ℝ}
theorem atG_le (h : grid i ≤ grid j) : atG i ≤ atG j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) P16.pos.le

theorem In.half (p : In (e+1) i r) : ∃ a : Bool, In e (cut e i a) r := by
  by_cases q : r ≤ atG (i+pitch e)
  · exact ⟨false,p.lo,q,p.strict⟩
  refine ⟨true,(lt_of_not_ge q).le,?_,fun _ => lt_of_not_ge q⟩
  change r ≤ atG (i+pitch e+pitch e)
  rw [add_assoc,← mul_two,show pitch e * 2 = pitch (e+1) by simp [pitch,pow_succ]]
  exact p.hi

theorem In.no (x : In e i r) (y : In e j u) (h : r ≤ u) : clash e i j = false := by
  apply Bool.eq_false_iff.mpr
  intro h0
  simp only [clash,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h0
  obtain ⟨a,b⟩ := h0
  exact (x.strict b).not_ge (h.trans (y.hi.trans (atG_le a)))

theorem On.live {q : Block} (p : On q e r u v) : q.empty e = false := by
  have t : r ≤ 0.850 := p.dom.2.2.2.1.elim id fun o =>
    o.elim p.ru.trans (p.ru.trans p.uv).trans
  have g : ¬ 8520000000 ≤ grid q.x := by
    intro z
    have h := atG_le (i:=576) z |>.trans p.a.lo
    norm_num [atG,dec,grid,P16.S] at h;linarith
  have m : Nat.ble 8520000000 (grid q.x) = false := Bool.eq_false_iff.mpr (fun z => g (Nat.ble_eq.mp z))
  simp [Block.empty,p.a.no p.b p.ru,p.b.no p.c p.uv,m]

theorem root_coverage (d : r ∈ Set.Icc (0.519:ℝ) 1.0623) :
    ∃ i, i<15 ∧ In 6 (64*i) r := by
  have h (n : ℕ) : r ≤ atG (64*(n+1)) → ∃ i, i<n+1 ∧ In 6 (64*i) r := by
    induction n with
    | zero =>
      intro hr
      exact ⟨0,by decide,by norm_num [atG,dec,grid,P16.S];linarith only [d.1],hr,by norm_num [grid]⟩
    | succ n ih =>
      intro hr
      rcases le_or_gt r (atG (64*(n+1))) with q|q
      · obtain ⟨i,u,v⟩ := ih q;exact ⟨i,by omega,v⟩
      · exact ⟨n+1,by omega,q.le,by rw [Nat.mul_succ] at hr;exact hr,fun _ => q⟩
  apply h 14
  norm_num [atG,dec,grid,P16.S]
  linarith only [d.2]

theorem place (d : P16.Domain r u v) (a : r ≤ u) (b : u ≤ v) :
    ∃ i, i<3375 ∧ On (root i) 6 r u v := by
  obtain ⟨x,hx,p⟩ := root_coverage d.1
  obtain ⟨y,hy,q⟩ := root_coverage d.2.1
  obtain ⟨z,hz,w⟩ := root_coverage d.2.2.1
  let i := 225*x + 15*y + z
  have t : root i = ⟨64*x,64*y,64*z⟩ := by simp only [root,i,Block.mk.injEq];omega
  exact ⟨i,by unfold i;omega,t.symm ▸ (show On ⟨64*x,64*y,64*z⟩ 6 r u v from ⟨p,q,w,d,a,b⟩)⟩
end
end T31.Rims
