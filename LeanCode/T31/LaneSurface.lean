module
public import T31.LaneSlice
public import T31.LanePhysical
public import T31.ColumnEnd

@[expose] public section

/-! No continuous interpolation or geometric support assumption in the
remaining interface. Interval checks must still bound derivatives, jumps
and the corners, and identify the physical price on the actual triangle. -/
namespace T31.One.Lane
open CaseGeometry Cert
noncomputable section
set_option maxHeartbeats 850000

def lowerAt (q : B4.Pack) (a : ℕ) := meshVal q.r.t (atN a 12 0)
def upperAt (q : B4.Pack) (a : ℕ) := meshVal q.r.t (atN a 12 1)
def lows (q : B4.Pack) (a b c : ℕ) : Fin 3 → ℝ :=
  ![lowerAt q a,lowerAt q b,lowerAt q c]
def highs (q : B4.Pack) (a b c : ℕ) : Fin 3 → ℝ :=
  ![upperAt q a,upperAt q b,upperAt q c]

def ReceiptAt (q : B4.Pack) (Y : Config) (s : Span Y q.r.d)
    (i : ℕ) (p : TP) (j a b c : ℕ) :=
  let l := lows q a b c
  let h := highs q a b c
  skip p j = false ∧ ∃ P : Cube,
    P (xyz q Y i 0) (xyz q Y i 1) (xyz q Y i 2) = T31.One.price (q:=q) s i ∧
    AxisData P l h (curveFee p j 0) (curveFee p j 1) (curveFee p j 2) (curveFee p j 3) (allow p j) ∧
    CornerData q i (rect a b c) (dueCube P l h off) (cubeH l h)

def JetReceipts (q : B4.Pack) (Y : Config) :=
  ∀ (s : Span Y q.r.d), B4.start q = true → Box Y q.r.d →
    ∀ i, i<58 → ∀ f x, q.r.faces[i]? = some f → q.pages[i]? = some x →
      B4.part q i f x = true → ∀ j a b c, j<f.cp.nl → keyed f.tp j (rect a b c) →
        InRange (meshVal q.r.t) (xyz q Y i 0) a → InRange (meshVal q.r.t) (xyz q Y i 1) b →
        InRange (meshVal q.r.t) (xyz q Y i 2) c → ReceiptAt q Y s i f.tp j a b c

variable {q : B4.Pack} {Y : Config} {A : Faceted Y}
theorem JetReceipts.surface (jets : JetReceipts q Y) (g : Ready31 A) (code : HasCode A q.r.d) :
    Surface q Y := by
  intro s st box i hi f x hf hx p j a b c k v r t w
  have ht : topology q.r.d = true := by
    unfold B4.start headOK common at st
    simp only [Bool.and_eq_true] at st
    exact st.1.1.1.1.1.1.1.1.1.1.2
  have H := (xyz_support g code ht hi).1
  obtain ⟨sk,P,e,D,K⟩ := jets s st box i hi f x hf hx p j a b c k v r t w
  let l := lows q a b c
  let h := highs q a b c
  obtain ⟨u,hu,eu⟩ := mix_exists (l:=l 0) (h:=h 0) r.1 r.2.1
  obtain ⟨v,hv,ev⟩ := mix_exists (l:=l 1) (h:=h 1) t.1 t.2.1
  have worder := w.1.trans w.2.1
  obtain ⟨w,hw,ew⟩ := mix_exists (l:=l 2) (h:=h 2) w.1 w.2.1
  have bds := D.lines off (r.1.trans r.2.1) (t.1.trans t.2.1) (by
    exact (worder : l 2 ≤ h 2)) hu hv hw
  refine ⟨sk,u,v,w,hu,hv,hw,dueCube P l h off,cubeH l h,?_,?_,bds.1,bds.2,K⟩
  · unfold dueCube
    rw [eu,ev,ew,e]
  · unfold cubeH
    rw [eu,ev,ew]
    exact mul_nonneg scale_pos.le H

theorem JetReceipts.tests (jets : JetReceipts q Y) (g : Ready31 A) (code : HasCode A q.r.d)
    (col : GeoColumns q.pg) : FaceTests q Y := surface_tests col (jets.surface g code)
end
end T31.One.Lane

-- The local theorem audit includes private lemmas.
