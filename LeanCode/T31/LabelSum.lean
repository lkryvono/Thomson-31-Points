module
public import T31.LabelLaw
public import T31.LabelMap

@[expose] public section

noncomputable section
namespace T31.Labels
open Finset Face CaseGeometry
open scoped RealInnerProductSpace
variable {Y : Config} {A : Faceted Y} {σ : Numbering} {s : ℕ}

def amount (g : Guide) (σ : Numbering) (i : Label) : ℝ := g.a (σ.symm i).val
def tilted (Y : Config) (g : Guide) (σ : Numbering) : Corners.Cost :=
  fun i j k => amount g σ i * Corners.ang Y i j k
def edgeDue (Y : Config) (T : Functions) (g : Guide) (σ : Numbering) (e : ℕ × ℕ) :=
  transfer T (g.arrow e.1 e.2) (chord Y (vertex σ e.1) (vertex σ e.2))

theorem amount_at (g : Guide) (σ : Numbering) {i : ℕ} (hi : i < 31) :
    amount g σ (vertex σ i) = g.a i := by
  simp [amount,vertex,Fin.ofNat,Nat.mod_eq_of_lt hi]

theorem amount_sum (g : Guide) (σ : Numbering) :
    ∑ i, amount g σ i = (wage g 31:ℝ) := by
  have eq (n : ℕ) : ∑ i ∈ range n, (g.a i:ℝ) = wage g n := by
    induction n with
    | zero => simp [wage]
    | succ n ih => rw [sum_range_succ,ih,wage,Nat.cast_add]
  rw [← eq,← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp σ.symm (fun i => (g.a i.val:ℝ))

theorem tilt_sym (g : Guide) (Y : Config) (σ : Numbering) : Corners.Symm (tilted Y g σ) := by
  intro i j k
  unfold tilted Corners.ang product
  rw [real_inner_comm (Y j) (Y k),angle_swap]

theorem transfer_cancel (h : Realizes A σ s) (T : Functions) (g : Guide) :
    ((darts s).map (edgeDue Y T g σ)).sum = 0 := by
  let f := edgeDue Y T g σ
  have swap (e : ℕ × ℕ) : f e.swap = -f e := by
    rcases e with ⟨i,j⟩
    change transfer T (g.arrow j i) (chord Y (vertex σ j) (vertex σ i)) =
      -transfer T (g.arrow i j) (chord Y (vertex σ i) (vertex σ j))
    rw [rev]
    exact cancel .. 
  have neg (l : List (ℕ × ℕ)) : ((l.map Prod.swap).map f).sum = -(l.map f).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,swap,ih];ring
  have e := (h.balanced.map f).sum_eq
  rw [neg] at e
  change ((darts s).map f).sum = 0
  linarith

theorem ang_at (hy : admissible Y) (i j k : Label) :
    ang (chord Y j k) (chord Y k i) (chord Y i j) = Corners.ang Y i j k := by
  rw [ang,angle_swap,rev Y k i,dot_chord hy,dot_chord hy,dot_chord hy]
  rfl

theorem corner_at (hy : admissible Y) (σ : Numbering) (g : Guide) (T : Functions)
    {i : ℕ} (hi : i < 31) (j k : ℕ) :
    due g T i j k (chord Y (vertex σ j) (vertex σ k)) (chord Y (vertex σ k) (vertex σ i))
      (chord Y (vertex σ i) (vertex σ j)) =
    tilted Y g σ (vertex σ i) (vertex σ j) (vertex σ k) + edgeDue Y T g σ (j,k) := by
  rw [due,tilted,amount_at g σ hi,ang_at hy]
  rfl

variable {P : Rates} {p : Price} {T : Functions}
set_option maxHeartbeats 600000
theorem single (h : TableOK P p T) (geo : Geometry A) (b : Bounds31 Y) (σ : Numbering)
    (g : Guide) (t : Trio) (ind : t.i < 31 ∧ t.j < 31 ∧ t.k < 31) (ht : tile σ t ∈ A.tiles)
    (l : List Atom) (ok : (sum P l).ok = true) (tot : (sum P l).mass = g.D) :
    (gain P g t (sum P l):ℝ) ≤ P16.S * (g.D * (P16.S * p.tileValue A (tile σ t)) +
      Corners.bill (tilted Y g σ) A (tile σ t) + ((arrows t).map (edgeDue Y T g σ)).sum) := by
  unfold tile at ht ⊢
  have a := face_bound h (tile_domain geo b ht) g t l ok tot
  rw [corner_at geo.admiss σ g T ind.1,corner_at geo.admiss σ g T ind.2.1,
    corner_at geo.admiss σ g T ind.2.2] at a
  rw [physical_F p ht,Corners.at_tile _ _ (tilt_sym g Y σ) ht]
  simp only [arrows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  exact a.trans_eq (by ring)
end T31.Labels

-- The local theorem audit includes private lemmas.
