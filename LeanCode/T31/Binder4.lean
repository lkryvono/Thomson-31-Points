module
public import T31.Axes4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Finset Cert CaseGeometry
noncomputable section

def labelAt (d : Data) (n i : ℕ) := Fin.ofNat 31 (field d n i)
def sorted (a b : Label) : Pair31 := if a < b then (a,b) else (b,a)
def dst (d : Data) (n : ℕ) := sorted (labelAt d n 2) (labelAt d n 3)

def Opposite {Y : Config} (A : Faceted Y) (d : Data) (n : ℕ) :=
  let e := ends d n
  let k := labelAt d n 2
  let l := labelAt d n 3
  field d n 2 < 31 ∧ field d n 3 < 31 ∧ k ≠ l ∧
    {e.1,e.2,k} ∈ A.tiles ∧ {e.1,e.2,l} ∈ A.tiles

/-- The oriented incidence part of the input hull code. -/
structure HasCode {Y : Config} (A : Faceted Y) (d : Data) : Prop where
  graph : Matches A d
  flags : ∀ n, n < 87 → Opposite A d n

variable {d : Data} {Y : Config} {A : Faceted Y}

theorem HasCode.agree (code : HasCode A d) : Assignment d (dst d) := by
  constructor
  · intro n hn
    obtain ⟨_,_,ne,_,_⟩ := code.flags n (mem_range.mp (mem_filter.mp hn).1)
    unfold dst sorted
    split
    · assumption
    rename_i r
    exact lt_of_le_of_ne (le_of_not_gt r) ne.symm
  intro n hn
  obtain ⟨u,v,_⟩ := code.flags n (mem_range.mp (mem_filter.mp hn).1)
  have f : (labelAt d n 2).val = field d n 2 := Nat.mod_eq_of_lt u
  have g : (labelAt d n 3).val = field d n 3 := Nat.mod_eq_of_lt v
  unfold dst sorted
  split
  · simp only [idP,opp,f,g]
  simp only [idP,opp,f,g]
  apply pid_swap

theorem HasCode.corners (code : HasCode A d) (hg : Ready31 A) (ht : topology d = true) :
    Flags A (fun e => labelAt d (sid d e) 2) (fun e => labelAt d (sid d e) 3) := by
  intro e he
  rw [← edges_eq ht code.graph hg] at he
  obtain ⟨n,hn,rfl⟩ := mem_image.mp he
  simp only [(ends_info ht (mem_range.mp hn)).2.2]
  exact (code.flags _ (mem_range.mp hn)).2.2

theorem HasCode.target (code : HasCode A d) (e : ℕ) (he : e ∈ Active d) :
    dst d e ∈ T31.Face.nonedges A := by
  have h := code.agree.sorted e he
  refine (T31.Face.nonedge_mem A _).mpr ⟨h,fun s => ?_⟩
  have c : isEdge (roleP d (dst d e)) = true := (code.graph _ _ h.ne).mpr s
  rw [code.agree.used _ he,isEdge,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at c
  omega

structure FrameBook (Y : Config) (d : Data) where
  F : ℕ → V ≃ₗᵢ[ℝ] V
  left : ∀ n, n<87 → F n (Y (labelAt d n 2)) =
    coords Y (ends d n).1 (ends d n).2 (labelAt d n 2) 1
  right : ∀ n, n<87 → F n (Y (labelAt d n 3)) =
    coords Y (ends d n).1 (ends d n).2 (labelAt d n 3) (-1)

theorem frame_book (hg : Ready31 A) (code : HasCode A d) : Nonempty (FrameBook Y d) := by
  have ex (n : ℕ) : ∃ f : V ≃ₗᵢ[ℝ] V, n < 87 →
      f (Y (labelAt d n 2)) = coords Y (ends d n).1 (ends d n).2 (labelAt d n 2) 1 ∧
      f (Y (labelAt d n 3)) = coords Y (ends d n).1 (ends d n).2 (labelAt d n 3) (-1) := by
    by_cases h : n < 87
    · obtain ⟨_,_,kl,t,s⟩ := code.flags n h
      obtain ⟨f,l,r⟩ := coords_exist hg kl t s
      exact ⟨f,fun _ => ⟨l,r⟩⟩
    exact ⟨LinearIsometryEquiv.refl ℝ V,fun p => (h p).elim⟩
  choose f hf using ex
  exact ⟨⟨f,fun n h => (hf n h).1,fun n h => (hf n h).2⟩⟩

def knot (d : Data) (i : ℕ) := (at40 d.kn i:ℝ) / scale
def length (Y : Config) (d : Data) (n : ℕ) := chord Y (ends d n).1 (ends d n).2
structure Span (Y : Config) (d : Data) where
  i : ℕ → ℕ
  u : ℕ → ℝ
  last : ∀ n, n < 87 → i n + 1 < d.k
  pos : ∀ n, n < 87 → 0 ≤ u n
  small : ∀ n, n < 87 → u n ≤ 1
  coord : ∀ n, n < 87 → length Y d n = (1-u n) * knot d (i n) + u n * knot d (i n+1)

theorem between {a : ℕ → ℝ} {x : ℝ} {n : ℕ} (p : a 0 < x) (q : x ≤ a n) :
    ∃ k, k < n ∧ a k < x ∧ x ≤ a (k+1) := by
  induction n with
  | zero => exact (not_le_of_gt p q).elim
  | succ n ih =>
    rcases lt_or_ge (a n) x with l|l
    · exact ⟨n,by omega,l,q⟩
    obtain ⟨k,c,b,r⟩ := ih l
    exact ⟨k,by omega,b,r⟩

theorem span_exists (hg : Ready31 A) (code : HasCode A d) (ht : topology d = true)
    (hk : knots d = true) : Nonempty (Span Y d) := by
  simp only [knots,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hk
  have sub (n : ℕ) : ∃ k : ℕ, ∃ t : ℝ, n < 87 → k+1 < d.k ∧ 0 ≤ t ∧ t ≤ 1 ∧
      length Y d n = (1-t) * knot d k + t * knot d (k+1) := by
    by_cases h : n < 87
    · have he : ends d n ∈ A.edges := by
        rw [← edges_eq ht code.graph hg]; exact mem_image_of_mem _ (mem_range.mpr h)
      have hr := (T31.Face.edge_mem A _).mp he
      have l : knot d 0 < length Y d n := by
        rw [knot,hk.1.1.2]
        unfold length scale
        linarith only [hg.geo.sep _ _ hr.1.ne]
      have r : length Y d n ≤ knot d (d.k-1) := by
        have v : (106230000000:ℝ) ≤ at40 d.kn (d.k-1) := by exact_mod_cast hk.1.2
        unfold length knot scale
        linarith only [hg.geo.short _ _ hr.2,v]
      obtain ⟨i,m,a,b⟩ := between l r
      have z := sub_pos.mpr (a.trans_le b)
      refine ⟨i,(length Y d n-knot d i)/(knot d (i+1)-knot d i),fun _ =>
        ⟨by omega,div_nonneg (sub_nonneg.mpr a.le) z.le,(div_le_one z).mpr (by linarith),?_⟩⟩
      field_simp
      ring
    exact ⟨0,0,fun c => (h c).elim⟩
  choose i u f using sub
  exact ⟨⟨i,u,fun n h => (f n h).1,fun n h => (f n h).2.1,fun n h => (f n h).2.2.1,
    fun n h => (f n h).2.2.2⟩⟩
end
end T31.One
