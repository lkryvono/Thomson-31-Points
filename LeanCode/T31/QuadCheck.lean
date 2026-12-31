module
public import T31.QuadTest
public import T31.QuadRadial

@[expose] public section
noncomputable section
namespace T31.Quad
set_option maxHeartbeats 850000
def score (P : Params) (i : Role) (r u v : ℝ) :=
  (P.R r + i.credit.val r + i.turn.val r * (r^2-u^2-v^2)/(2*u*v)) + (rd P.q + rd i.extra)*α r u v

theorem side_le {P : Params} {a : Box} {A : Axis} {x : ℝ} (i : Role) (y z : ℝ) (len : P.H.length ≤ 22)
    (ok : valid P.H a A = true) (hx : Has a x) (xp : 0 < x) :
    (rail i A).L.side (rd P.q) x y z ≤ score P i x y z := by
  have g := affine_bound len (valid_head ok) xp hx
  unfold score Line.side Line.term
  refine add_le_add ?_ le_rfl
  refine add_le_add ?_ le_rfl
  simp only [Line.phi,Rail.L,rail,rd_add,Aff.val] at *
  linarith

theorem check_sound {P : Params} {D : Kind} {i j k : Role} {a b c : Box} {A B C : Axis} {t : Tree}
    {x y z : ℝ} (len : P.H.length ≤ 22)
    (xp : 0 < x) (yp : 0 < y) (zp : 0 < z)
    (ab : D.ab = true → x ≤ y) (bc : D.bc = true → y ≤ z)
    (cp : 0 ≤ cap (rd P.p) x y z)
    (hx : Has a x) (hy : Has b y) (hz : Has c z)
    (ra : valid P.H a A = true) (rb : valid P.H b B = true) (rc : valid P.H c C = true)
    (ok : check P D i j k a b c A B C t = true) :
    rd D.L ≤ score P i x y z + score P j y z x + score P k z x y := by
  induction t generalizing a b c A B C with
  | low w =>
    have t := test_sound (i:=rail i A) (j:=rail j B) (k:=rail k C) (q:=P.q)
      (w:=w) (L:=D.L) ok (has_pt P.p) hx hy hz cp
    rw [value,zero_mul,sub_zero] at t
    exact t.trans (add_le_add (add_le_add (side_le i y z len ra hx xp)
      (side_le j z x len rb hy yp)) (side_le k x y len rc hz zp))
  | apart =>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    exfalso
    rcases ok with (⟨d,h⟩|⟨d,h⟩)|⟨⟨d,e⟩,h⟩
    · exact hx.inOrder hy (ab d) h
    · exact hy.inOrder hz (bc d) h
    · exact hx.inOrder hz ((ab d).trans (bc e)) h
  | plane =>
    simp only [check,decide_eq_true_eq] at ok
    have le := cp.trans (plane_sound (has_pt P.p) hx hy hz).2
    exact (not_lt.mpr (rd_le.mp (by simpa [rd] using le : rd 0 ≤ _)) ok).elim
  | r l r ih ih' =>
    cases A with
    | endPt => simp [check] at ok
    | split g L R =>
      simp only [check,Bool.and_eq_true] at ok
      rcases hx.split with h|h
      · exact ih h hy hz (valid_left ra).1 rb rc ok.1
      · exact ih' h hy hz (valid_left ra).2 rb rc ok.2
  | u l r ih ih' =>
    cases B with
    | endPt => simp [check] at ok
    | split g L R =>
      simp only [check,Bool.and_eq_true] at ok
      rcases hy.split with h|h
      · exact ih hx h hz ra (valid_left rb).1 rc ok.1
      · exact ih' hx h hz ra (valid_left rb).2 rc ok.2
  | v l r ih ih' =>
    cases C with
    | endPt => simp [check] at ok
    | split g L R =>
      simp only [check,Bool.and_eq_true] at ok
      rcases hz.split with h|h
      · exact ih hx hy h ra rb (valid_left rc).1 ok.1
      · exact ih' hx hy h ra rb (valid_left rc).2 ok.2

theorem walk_sound {α β : Type} {f : α → β → Bool} {l : List α} {r : List β} (ok : walk f l r = true)
    {x : α} (h : x ∈ l) : ∃ t, f x t = true := by
  induction l generalizing r with
  | nil => simp at h
  | cons a l ih =>
    cases r with
    | nil => simp [walk] at ok
    | cons b r =>
      simp only [walk,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp h with e|e
      · exact ⟨b,e.symm ▸ ok.1⟩
      · exact ih ok.2 e
end T31.Quad

-- The local theorem audit includes private lemmas.
