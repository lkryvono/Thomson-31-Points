module
public import T31.AltLower

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Sorted
open Speed Fix Fix.G13 Words
noncomputable section

/-- One parent axis per three adjacent nodes. A site can fall back to
the direct test, e.g. a site at the exact minimum. The new F is in
the projection table itself, without any second copy in a child file. -/
structure Roof where
  geom : G.Geometry
  P : ℕ
  n : ℕ
  size : ℕ
  cells : ℕ → ℕ
  slot : ℕ → ℕ
  first : ℕ → ℕ
  next : ℕ → ℕ
  last : ℕ → ℕ

namespace Roof
variable (r : Roof)
def top (a : ℕ) := G.node r.P (a/3)
def knot (a : ℕ) := G.node r.geom.N a
def axes := Lanes.every (fun a => wider (r.knot a) (r.top a)) r.n
def arg (q j : ℕ) := G.node r.P (field q 8 j)
def roof (i : ℕ) :=
  let q := r.cells i
  guard (r.arg q 0) (r.arg q 1) (r.arg q 2) r.geom.W (q >>> 24) (q >>> 152)
def prepared := r.axes && Lanes.every r.roof r.size
def agrees (q j a : ℕ) := Nat.blt a r.n && Nat.beq (a/3) (field q 8 j)
def below (t i a b c : ℕ) :=
  let q := r.cells i
  let L := sumLoss (r.knot a) (r.knot b) (r.knot c) (q >>> 152)
  let H := field r.geom.hints 256 t
  Nat.blt i r.size && r.agrees q 0 a && r.agrees q 1 b && r.agrees q 2 c &&
    (row r.geom t).check (r.knot a) (r.knot b) (r.knot c) (at64 H 0) (at64 H 1) L
def test (t : ℕ) :=
  let i := r.slot t
  bif Nat.beq i 65535 then G13.test r.geom t (r.first t) (r.next t) (r.last t)
  else r.below t i (r.first t) (r.next t) (r.last t)
def right (t : ℕ) :=
  proved (r.knot (r.first t)) (r.knot (r.next t)) (r.knot (r.last t)) r.geom.W (row r.geom t)

theorem enlarge {a q j : ℕ} (e : r.axes=true) (h : r.agrees q j a = true) :
    wider (r.knot a) (r.arg q j) = true := by
  simp only [agrees,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
  unfold arg
  rw [← h.2]
  exact Lanes.all_true e _ h.1

theorem read (prep : r.prepared = true) {t : ℕ} (ok : r.test t = true) : r.right t := by
  rw [prepared,Bool.and_eq_true] at prep
  simp only [test] at ok
  cases h : Nat.beq (r.slot t) 65535 <;> rw [h] at ok
  · simp only [Bool.cond_false,below,Bool.and_eq_true,Nat.blt_eq] at ok
    obtain ⟨⟨⟨⟨i,x⟩,y⟩,z⟩,w⟩ := ok
    exact inherited (r.enlarge prep.1 x) (r.enlarge prep.1 y) (r.enlarge prep.1 z)
      (Lanes.all_true prep.2 _ i) w
  · exact direct ok

def group (k n : ℕ) := Lanes.every (fun i => r.test (k+i)) n
theorem append {k n : ℕ} (e : r.group 0 k = true) (h : r.group k n = true) :
    r.group 0 (k+n) = true := by
  induction n with
  | zero => exact e
  | succ n ih =>
    simp only [group,Lanes.every,Bool.and_eq_true] at h ⊢
    exact ⟨ih h.1,by rw [zero_add]; exact h.2⟩

/-- A page index can be shared by all colours and all slopes. -/
theorem linked {s : Sample} {n : ℕ} (prep : r.prepared = true) (g : r.group 0 n = true)
    (b : s.q<n) (geom : s.d.geom=r.geom)
    (u : s.p=r.first s.q) (v : s.u=r.next s.q) (w : s.v=r.last s.q) :
    Linked s := by
  unfold Linked
  rw [geom,u,v,w]
  have ok := Lanes.all_true g s.q b
  simp only [zero_add] at ok
  intro i j k X Y Z a b c l m n0 s0
  exact r.read prep ok l m n0 s0
end Roof
end
end T31.Sorted

-- The local theorem audit includes private lemmas.
