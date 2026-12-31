module
public import T31.LabelCore
public import T31.P16Real
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! The verified table interface is the signed `RawOK`. The four functions
at positive indices completely determine the zero and negative codes. -/
noncomputable section
namespace T31.Labels
open Face CaseGeometry
set_option maxHeartbeats 600000
structure Functions where
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ
  d : ℝ → ℝ

def transfer (T : Functions) (p : Vec) (r : ℝ) :=
  p.a*T.a r + p.b*T.b r + p.c*T.c r + p.d*T.d r
def Functions.corner (T : Functions) (n : ℕ) (r : ℝ) := transfer T (digit n) r
def Fits (B : Vec) (T : Functions) (r : ℝ) :=
  |T.a r| ≤ B.a ∧ |T.b r| ≤ B.b ∧ |T.c r| ≤ B.c ∧ |T.d r| ≤ B.d

structure TableOK (P : Rates) (p : Price) (T : Functions) : Prop where
  harmonic : p.Valid
  baseline : (P.base : ℝ) ≤ P16.S * (p.base - 385.530839)
  bounded : ∀ r ∈ Set.Icc (0.519:ℝ) 1.0623, Fits P.B T r
  cells : T31.Search.P.RawOK (P16.valid p P.W T.corner) P.price

variable {P : Rates} {p : Price} {T : Functions} {r u v : ℝ}
theorem cancel (g : Guide) (T : Functions) (i j : ℕ) (r : ℝ) :
    transfer T (g.arrow i j) r = -transfer T (g.arrow j i) r := by
  rcases lt_trichotomy i j with ij|rfl|ji
  · simp [Guide.arrow,ij,not_lt.mpr ij.le,transfer,neg]; ring
  · simp [Guide.arrow,blank,transfer]
  · simp [Guide.arrow,ji,not_lt.mpr ji.le,transfer,neg]; ring

theorem diff_term {x : ℝ} {a : ℤ} (h : |x| ≤ a) (m n : ℤ) :
    (m:ℝ)*x - n*x ≤ |(m:ℝ) - n| * a := by
  rw [← sub_mul]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem debit_sound (b : Vec) (fit : Fits b T r) (m n : Vec) :
    transfer T m r - transfer T n r ≤ (debit b m n : ℝ) := by
  have a := diff_term fit.1 m.a n.a
  have y := diff_term fit.2.1 m.b n.b
  have z := diff_term fit.2.2.1 m.c n.c
  have w := diff_term fit.2.2.2 m.d n.d
  unfold debit transfer
  push_cast
  linarith

def ang (r u v : ℝ) := angle (Jet.dot.v r) (Jet.dot.v u) (Jet.dot.v v)
def raw (T : Functions) (m : Mean) (r u v : ℝ) :=
  (m.w:ℝ) * (ang r u v - 1.12) + transfer T m.e r

theorem cnt (P : Rates) (T : Functions) (m : Mean) (r u v : ℝ) (i n : ℕ) :
    raw T (count P m i n) r u v = raw T m r u v + n * P16.corner P.W T.corner i r u v := by
  unfold raw count P16.corner Functions.corner
  simp only [inc,transfer,ang]
  push_cast; ring

theorem law_bound (h : TableOK P p T) (d : P16.Domain r u v) (l : List Atom)
    (ok : (sum P l).ok = true) :
    ((sum P l).bill:ℝ) ≤ (sum P l).mass * (P16.S * p.F r u v) +
      raw T (sum P l).a r u v + raw T (sum P l).b u v r + raw T (sum P l).c v r u := by
  induction l with
  | nil => simp [sum,raw,start,blank,transfer]
  | cons z l ih =>
    simp only [sum,Bool.and_eq_true,decide_eq_true_eq] at ok
    have e := h.cells z.i z.j z.k ok.1.1 ok.1.2.1 ok.1.2.2 r u v d
    unfold P16.score at e
    have a := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg z.m)
    simp only [sum,cnt]
    push_cast
    linarith only [a,ih ok.2]

theorem near_angle (r u v : ℝ) : |ang r u v - 1.12| ≤ ((3:ℤ):ℝ) := by
  unfold ang angle
  generalize _ / Real.sqrt _ = z
  push_cast
  exact abs_le.mpr ⟨by linarith [Real.arccos_nonneg z],by linarith [Real.arccos_le_pi z,Real.pi_lt_d2]⟩

def due (g : Guide) (T : Functions) (i j k : ℕ) (r u v : ℝ) :=
  g.a i * ang r u v + transfer T (g.arrow j k) r
theorem penalty_sound (fit : Fits P.B T r) (g : Guide) (m : Mean) (i j k : ℕ) (u v : ℝ) :
    raw T m r u v - (penalty P g i j k m:ℝ) + 1.12*g.a i ≤ due g T i j k r u v := by
  have e := diff_term (near_angle r u v) m.w (g.a i)
  have f := debit_sound _ fit m.e (g.arrow j k)
  unfold penalty due raw
  push_cast at *
  linarith only [e,f]

theorem face_bound (h : TableOK P p T) (d : P16.Domain r u v) (g : Guide) (t : Trio)
    (l : List Atom) (ok : (sum P l).ok = true) (tot : (sum P l).mass = g.D) :
    (gain P g t (sum P l):ℝ) ≤ P16.S * ((g.D:ℝ) * (P16.S * p.F r u v) +
      due g T t.i t.j t.k r u v + due g T t.j t.k t.i u v r + due g T t.k t.i t.j v r u) := by
  have a := law_bound h d l ok
  rw [tot] at a
  have b := penalty_sound (P:=P) (h.bounded _ d.1) g (sum P l).a t.i t.j t.k u v
  have c := penalty_sound (P:=P) (h.bounded _ d.2.1) g (sum P l).b t.j t.k t.i v r
  have e := penalty_sound (P:=P) (h.bounded _ d.2.2.1) g (sum P l).c t.k t.i t.j r u
  unfold gain
  simp only [Int.ofNat_eq_natCast,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
    Nat.cast_add]
  unfold P16.S at *
  linarith only [a,b,c,e]
end T31.Labels

-- The local theorem audit includes private lemmas.
