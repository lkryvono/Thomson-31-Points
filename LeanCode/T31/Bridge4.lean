module
public import T31.FixedRadial
public import T31.Tile4
public import T31.Common4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Cert CaseGeometry
noncomputable section

theorem chainSize {q : B4.Pack} {i : ℕ} {a : List Cert.Face} {x : List B4.Extra}
    (ok : B4.chain q i a x = true) : i + a.length = 58 := by
  induction a generalizing x i with
  | nil =>
    cases x with
    | nil => exact Nat.eq_of_beq_eq_true ok
    | cons => simp [B4.chain] at ok
  | cons a t ih =>
    cases x with
    | nil => simp [B4.chain] at ok
    | cons x xs =>
      rw [B4.chain,Bool.and_eq_true] at ok
      have u := ih ok.2
      rw [List.length_cons,Nat.add_comm t.length,← Nat.add_assoc]
      exact u

variable {q : B4.Pack} {Y : Config} {A : Faceted Y}
def price (s : Span Y q.r.d) (i : ℕ) :=
  ∑ j : Fin 3, physicalSide s (dir q.r.d i j)
def xyz (q : B4.Pack) (Y : Config) (i j : ℕ) := sideR Y q.r.d (dir q.r.d i j)
def LocalHit (q : B4.Pack) (Y : Config) (i : ℕ) (f : Cert.Face) (x : B4.Extra) :=
  ∃ p : TP, p.goal = f.tp.goal ∧ p.values = f.tp.values ∧ p.refs = f.tp.refs ∧
   wireOK p x.w = true ∧ Reached p x.w (meshVal q.r.t) (xyz q Y i 0) (xyz q Y i 1) (xyz q Y i 2)

theorem localHit (ht : topology q.r.d = true) (box : Box Y q.r.d)
    {i : ℕ} (hi : i<58) {f : Cert.Face} {x : B4.Extra}
    (ok : B4.part q i f x = true) : LocalHit q Y i f x := by
  simp only [B4.part,Bool.and_eq_true] at ok
  have hr (j : ℕ) (hj : j<3) := slice_range ht box hi hj (forall_ok ok.1.1.1.1.1.2 j hj)
  exact walk4_sound ok.2 (hr 0 (by decide)) (hr 1 (by decide)) (hr 2 (by decide))

def CellRule (q : B4.Pack) (Y : Config) :=
  ∀ (s : Span Y q.r.d), B4.start q = true → Box Y q.r.d →
    ∀ i, i<58 → ∀ f x, q.r.faces[i]? = some f → q.pages[i]? = some x →
      B4.part q i f x = true → LocalHit q Y i f x → ((off:ℝ)-f.tp.goal)/scale ≤ price (q:=q) s i

theorem localCheck (ok : B4.check q = true) (g : CellRule q Y)
    (s : Span Y q.r.d) (b : FrameBook Y q.r.d) (h : B4.start q = true) (box : Box Y q.r.d) :
    FaceRule q ((rates s b).cost q.r.d Y) := by
  intro i f x hf hx p
  have ht := start_top ok
  have u := chainSize (Bool.and_eq_true_iff.mp ok).2
  have hi : i < 58 := by
    obtain ⟨hl,_⟩ := List.getElem?_eq_some_iff.mp hf
    omega
  rw [Nat.zero_add] at p ⊢
  have r := g s h box i hi f x hf hx p (localHit ht box hi p)
  apply le_trans r
  exact le_of_eq (Finset.sum_congr rfl fun j _ => (side_core ht b s (dir_lt ht hi j.isLt)).symm)

/-- All inputs except the analytic interpretation of each selected terminal. -/
theorem check_energy (hg : Ready31 A) (code : HasCode A q.r.d) (pt : PairTest A)
    (cells : CellRule q Y) (box : Box Y q.r.d) (ok : B4.check q = true) :
    385.530838064 - ((q.r.d.mu:ℝ)/scale * (q.r.d.T/scale - Ball.Cert.Packed.dist q.r.d.C Y)) < energy Y :=
  Lane.check_to_energy hg code pt Lane.shared (localCheck ok cells) box ok

theorem check_min (hy : minimizes Y) (bounds : Bounds31 Y) (hg : Ready31 A)
    (code : HasCode A q.r.d) (cells : CellRule q Y) (box : Box Y q.r.d) (ok : B4.check q = true) :
    385.530838064 - ((q.r.d.mu:ℝ)/scale * (q.r.d.T/scale - Ball.Cert.Packed.dist q.r.d.C Y)) < energy Y :=
  check_energy hg code (pairTest_of_min hy bounds hg) cells box ok
end
end T31.One
