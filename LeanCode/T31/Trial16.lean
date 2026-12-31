module
public import T31.Cache16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Trial
open Speed Lanes Axes
noncomputable section

/-- Pages can be proved separately. The start and size are part of the type. -/
def All (p : ℕ → Bool) (start n : ℕ) := every (fun i => p (start+i)) n = true
theorem All.get {p : ℕ → Bool} {start n : ℕ} (h : All p start n) (i : ℕ)
    (l : start ≤ i) (u : i < start+n) : p i = true := by
  have t := all_true h (i-start) (by omega)
  rwa [Nat.add_sub_of_le l] at t

theorem All.append {p : ℕ → Bool} {start n m : ℕ}
    (h : All p start n) (g : All p (start+n) m) : All p start (n+m) := by
  apply ofAll
  intro i hi
  by_cases z : i<n
  · exact h.get _ (by omega) (by omega)
  · exact g.get _ (by omega) (by omega)

structure Unit where
  a : Tile
  n : ℕ
  T : ℕ
  I : ℕ
  coord : ℕ
  seg : ℕ
  dest : ℕ
  split : Bool
  reject : Bool

def Unit.cell (t : Unit) (j : ℕ) := at64 t.coord j
def Unit.to (t : Unit) (b : ℕ) := at64 t.dest b
def Unit.idx (t : Unit) (b j : ℕ) := at64 t.seg (3*b+j)
def Unit.onBoxes (t : Unit) (q : ℕ → Bool) :=
  if t.reject then skip t.a 8 else if t.split then every q 8 else q 8
def Unit.used (t : Unit) (b : ℕ) := if t.split then b<8 else b=8
theorem Unit.all {t : Unit} {q : ℕ → Bool} {b : ℕ} (h : t.onBoxes q = true)
    (z : t.reject = false) (l : t.used b) : q b = true := by
  simp only [onBoxes,z,Bool.false_eq_true,↓reduceIte] at h
  unfold used at l
  split at h
  · rename_i e; rw [if_pos e] at l;exact all_true h _ l
  · rename_i e; rw [if_neg e] at l;exact l.symm ▸ h

structure Tape where
  count : ℕ
  atId : ℕ → Unit
  pool : ℕ → Segment
  dim : ℕ
  g : Grid
  W : ℕ
  f : Bool

namespace Tape
variable (d : Tape) (c : Axes.Source)
def rail (i : ℕ) := Segment.ok c d.f d.g d.W (d.pool i)
def found (t : Unit) (b j : ℕ) :=
  let k := t.idx b j
  Nat.blt k d.dim && Segment.same ⟨t.cell j,t.a,b,j⟩ (d.pool k)
def lookup (i : ℕ) :=
  let t := d.atId i
  t.onBoxes (fun b => every (fun j => d.found t b j) 3)
def geometry (i : ℕ) :=
  let t := d.atId i
  t.reject || vAll t.a.N t.a.V
def curvature (i : ℕ) :=
  let t := d.atId i
  t.onBoxes (lossCheck d.f t.a.N t.a.D d.W t.a.B)
def labels (i : ℕ) :=
  let t := d.atId i
  t.reject || (header d.f t.a.N d.W t.n t.T && bank d.f d.W)
def send (i b : ℕ) :=
  let t := d.atId i
  let k := t.to b
  let y := verdict d.f d.W t.a b t.n t.T
  if Nat.beq k 0 then Nat.beq y (F.high t.n) else
    let a := d.atId (k-1)
    Nat.ble k i && Nat.beq a.coord t.coord && proper t.a a.a b &&
      routeOK t.n t.T y a.n a.T a.I

def costs (i : ℕ) := (d.atId i).onBoxes (d.send i)
def area (t : Unit) := fun j => d.g.piece (t.cell j)
def covered (t : Unit) :=
  covers (c.schema d.f d.W) d.f t.a 8 t.n t.T (d.area t)

structure Checked : Prop where
  cert : c.certified = true
  rows : All (d.rail c) 0 d.dim
  read : All d.lookup 0 d.count
  vtx : All d.geometry 0 d.count
  err : All d.curvature 0 d.count
  wt : All d.labels 0 d.count
  pay : All d.costs 0 d.count

variable {c d}
theorem at_box {i b : ℕ} (v : d.Checked c) (hi : i<d.count)
    (r : (d.atId i).reject = false) (p : (d.atId i).used b)
    (ih : ∀ j < i, d.covered c (d.atId j)) :
    let t := d.atId i
    covers (c.schema d.f d.W) d.f t.a b t.n t.T (d.area t) := by
  let t := d.atId i
  have head := v.wt.get i (by omega) (by omega)
  have corners := v.vtx.get i (by omega) (by omega)
  simp only [labels,geometry,r,Bool.false_or,Bool.and_eq_true] at head corners
  have loss := Unit.all (v.err.get i (by omega) (by omega)) r p
  have gate : basics d.f d.W t.a b t.n t.T = true := by
    simp only [basics,Bool.and_eq_true]
    exact ⟨⟨head,corners⟩,loss⟩
  have lines : Rows (c.schema d.f d.W) d.f d.W t.a b t.n t.T (d.area t) := by
    apply c.rows d.f d.g d.W v.cert
    rw [Axes.Source.checked,Bool.and_eq_true]
    refine ⟨head.1,ofAll ?_⟩
    intro j hj
    have rr := Unit.all (q:=fun b => every (fun j => d.found (d.atId i) b j) 3)
      (v.read.get i (by omega) (by omega)) r p
    have e := all_true rr j hj
    simp only [found,Bool.and_eq_true,Nat.blt_eq] at e
    exact (Segment.reuse e.2 c d.f d.g d.W).trans (v.rows.get _ (Nat.zero_le _) (by simpa using e.1))
  have ok := Unit.all (v.pay.get i (by omega) (by omega)) r p
  simp only [send] at ok
  split at ok
  · exact covers.done lines gate ok
  · rename_i e
    rw [Nat.beq_eq] at e
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
    obtain ⟨⟨⟨l,y⟩,m⟩,z⟩ := ok
    apply covers.reduce lines gate z
    apply covers.map m
    have w := ih ((d.atId i).to b-1) (by omega)
    have eq : d.area (d.atId ((d.atId i).to b - 1)) = d.area t := by
      unfold area Unit.cell
      rw [y]
    rw [covered,eq] at w
    exact w

theorem sound (v : d.Checked c) {i : ℕ} (hi : i<d.count) : d.covered c (d.atId i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases h : (d.atId i).reject with
    | true =>
      have e := v.pay.get i (by omega) (by omega)
      simp only [costs,Unit.onBoxes,h,↓reduceIte] at e
      intro _ _ _ _ _ _ _ _ dom p
      exact (skip_sound p dom e).elim
    | false =>
      have a := fun b (p : (d.atId i).used b) =>
        at_box v hi h p (fun j hj => ih j hj (hj.trans hi))
      cases z : (d.atId i).split with
      | true => exact covers.split (fun b hb => a b (by simpa [Unit.used,z] using hb))
      | false => exact a 8 (by simp [Unit.used,z])
end Tape
end
end T31.Trial
