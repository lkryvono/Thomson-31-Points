module
public import T31.R6.Blocks
public import T31.R6.Grid
public import T31.Skip16

@[expose] public section
namespace T31.Rims
open Face
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
def region (e i z : ℕ) :=
  match z with
  | 0 => Nat.ble (grid (i+pitch e)) 7470000000
  | 1 => Nat.ble 7470000000 (grid i) && Nat.ble (grid (i+pitch e)) 8520000000
  | 2 => Nat.ble 8520000000 (grid i)
  | _ => false
def lineIn (B : Bank) (e i j : ℕ) :=
  let b := B.b j
  decide (B.x b ≤ (grid i:ℤ) ∧ (grid (i+pitch e):ℤ) ≤ B.y b) && region e i (B.zone b)
def inside (B : Bank) (e : ℕ) (q : Block) (t : UnitBox) :=
  lineIn B e q.x t.i && lineIn B e q.y t.j && lineIn B e q.z t.k
def segment (e i : ℕ) :=
  Fix.side (Fix.input ⟨Nat.add Speed.C (grid i),Nat.add Speed.C (grid (i+pitch e))⟩)
def reject (e : ℕ) (q : Block) :=
  let x := segment e q.x
  let y := segment e q.y
  let z := segment e q.z
  Lanes.outside (Fix.grams x y z) ((x.u.pp y.u).pp z.u)
noncomputable section
variable {B : Bank} {D : Plan} {q : Block} {e i j z : ℕ} {r u v : ℝ} {t : UnitBox}

theorem In.applies (h : In e i r) (c : region e i z = true) : Coeff.applies z r := by
  match z with
  | 0 =>
    have p := h.hi.trans (atG_le (j:=384) (Nat.ble_eq.mp c))
    left;exact ⟨rfl,by norm_num [atG,dec,grid,P16.S] at p ⊢;exact p⟩
  | 1 =>
    have a := (atG_le (i:=384) (Nat.ble_eq.mp (Bool.and_eq_true _ _ |>.mp c).1)).trans h.lo
    have b := h.hi.trans (atG_le (j:=576) (Nat.ble_eq.mp (Bool.and_eq_true _ _ |>.mp c).2))
    right;left;refine ⟨rfl,?_⟩
    norm_num [atG,dec,grid,P16.S,Face.C] at a b ⊢;exact ⟨a,b⟩
  | 2 =>
    have a : 8520000000 ≤ grid i := Nat.ble_eq.mp c
    have b := lt_of_le_of_lt (atG_le (i:=576) a) (h.strict (by omega))
    right;right;refine ⟨rfl,?_⟩
    norm_num [atG,dec,grid,P16.S,Face.C] at b ⊢;exact b
  | _+3 => contradiction

theorem In.part (h : In e i r) (test : lineIn B e i j = true) :
    r ∈ Set.Icc (dec (B.x (B.b j))) (dec (B.y (B.b j))) ∧
    Coeff.applies (B.zone (B.b j)) r := by
  simp only [lineIn,Bool.and_eq_true,decide_eq_true_eq] at test
  exact ⟨⟨(dec_le test.1.1).trans h.lo,h.hi.trans (dec_le test.1.2)⟩,h.applies test.2⟩

theorem grid_v (i) : Fix.v (Nat.add Speed.C (grid i)) = atG i := by
  change Fix.v (Speed.C+grid i) = _
  rw [← Plan.numeral];simp [atG,Plan.num]
theorem In.good (h : In e i r) : Fix.Good (segment e i) r := by
  apply Fix.Mem.side
  intro _
  change Fix.v (Nat.add Speed.C (grid i)) ≤ r ∧ r ≤ Fix.v (Nat.add Speed.C (grid (i+pitch e)))
  rw [grid_v,grid_v]
  exact ⟨h.lo,h.hi⟩
theorem On.live_support (h : On q e r u v) (bad : reject e q = true) : False := by
  have x := h.a.good
  have y := h.b.good
  have z := h.c.good
  exact (Lanes.outside_sound bad (x.grams y z) ((x.len.pp y.len).pp z.len)).not_ge
      (P16.support_cut (by norm_num : (0.845:ℝ)^2<1) h.dom.2.2.2.2)

theorem On.goal (h : On q e r u v) (p : B.Valid D) (ok : D.Ready)
    (test : B.pay D t = true) (cover : inside B e q t = true) : D.goal r u v := by
  simp only [inside,Bool.and_eq_true] at cover
  obtain ⟨hr,ra⟩ := h.a.part cover.1.1
  obtain ⟨hu,ua⟩ := h.b.part cover.1.2
  obtain ⟨hv,va⟩ := h.c.part cover.2
  exact p.solid ok test hr hu hv ra ua va
end
end T31.Rims
