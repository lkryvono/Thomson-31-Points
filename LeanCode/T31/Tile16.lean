module
public import T31.BoxGate16
public import T31.Gather16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed
open Face (Interval Jet Branch Price)
noncomputable section

structure Tile where
  N : ℕ
  D : ℕ
  V : ℕ
  B : ℕ

structure Scheme where
  p : Price
  W : ℕ → Face.P16.Wt
  T : ℕ → Face.P16.Tr
  code : ℕ → ℕ → ℕ

def natural (p : Price) (W : Face.P16.Wt) (T : Face.P16.Tr) : Scheme := ⟨p,fun _ => W,fun _ => T,edge⟩
def folded (p : Price) (W : Face.P16.Wt) (T : Face.P16.Tr) : Scheme :=
  ⟨p,fun x j => W (upperNib x j),
  fun x j r => T (route x j) r + (W (upperNib x j):ℝ)*1.12,fun _ j => 10*j⟩

def Scheme.proves (s : Scheme) (f : Bool) (x : ℕ) (r u v : ℝ) :=
  Face.P16.Point s.p (s.W x) (s.T x) (target f x)
    (s.code x 0) (s.code x 1) (s.code x 2) r u v

/-- Fixed restrictions on a coordinate, used e.g. for assigning each cut point
to just one physical branch. Enclosures still include both interpolation tips. -/
abbrev Region := ℕ → Set ℝ
def contains (a : Tile) (b : ℕ) (r u v : ℝ) :=
  r ∈ span a.N b 0 ∧ u ∈ span a.N b 1 ∧ v ∈ span a.N b 2
def covers (s : Scheme) (f : Bool) (a : Tile) (b n T : ℕ) (R : Region) :=
  ∀ l<n, ∀ r ∈ R 0, ∀ u ∈ R 1, ∀ v ∈ R 2, Face.P16.Domain r u v →
    contains a b r u v → s.proves f (row T l) r u v
def Rows (s : Scheme) (f : Bool) (W : ℕ) (a : Tile) (b n T : ℕ) (R : Region) :=
  ∀ l<n, ∀ j, j<3 →
    let x := row T l
    ∃ i : Branch, Line f a.N a.D W b x j i ∧
      ∀ r ∈ R j, r ∈ span a.N b j → Face.P16.Fits i s.p (s.W x) (s.T x) (s.code x j) r

def basics (f : Bool) (W : ℕ) (a : Tile) (b n T : ℕ) :=
  header f a.N W n T && bank f W && vAll a.N a.V && lossCheck f a.N a.D W a.B b
def verdict (f : Bool) (W : ℕ) (a : Tile) (b n T : ℕ) :=
  pass f (shared f a.N W a.V a.B n T) b
variable {s : Scheme} {R : Region} {f : Bool} {W T b n l : ℕ} {a : Tile}
theorem hit (z : Rows s f W a b n T R) (h : basics f W a b n T = true)
    (hl : l<n) (g : flag l (verdict f W a b n T)) {r u v : ℝ}
    (hr : r ∈ R 0) (hu : u ∈ R 1) (hv : v ∈ R 2) (p : contains a b r u v) :
    s.proves f (row T l) r u v := by
  simp only [basics,Bool.and_eq_true] at h
  have E : Passed f a.N a.D W a.V a.B b n T l := ⟨h.1.1.1,h.1.1.2,h.1.2,h.2,hl,g⟩
  obtain ⟨i,x,ix⟩ := z l hl 0 (by decide)
  obtain ⟨j,y,jy⟩ := z l hl 1 (by decide)
  obtain ⟨k,w,kw⟩ := z l hl 2 (by decide)
  exact E.box x y w p.1 p.2.1 p.2.2 (ix _ hr p.1) (jy _ hu p.2.1) (kw _ hv p.2.2)

end
end T31.Lanes
