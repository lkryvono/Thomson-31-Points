module
public import T31.RedPage
public import T31.TiltRoute
public import T31.Deliver16
@[expose] public section
noncomputable section
namespace G16.Red
open Trial Lanes
set_option maxRecDepth 8192
def soundRead (read : ReadCheck) := ∀ d i, read d i = true →
    let t := d.translate.atId i
    t.reject = false → ∀ b, t.used b → d.translate.referenced t b
def soundPoint (p : VertexCheck) := ∀ k, p k = true →
    T31.Lanes.roomWord k.v = true ∧ T31.Lanes.Tilt.soundV k.x k.y k.z k.v

theorem found {d : T31.Trial.Tape} {t : T31.Trial.Unit} {b : ℕ}
    (h : T31.Lanes.every (fun j => d.found t b j) 3 = true) : d.referenced t b := by
  intro j hj
  have e := T31.Lanes.all_true h _ hj
  simp only [T31.Trial.Tape.found,Bool.and_eq_true,Nat.blt_eq] at e
  exact ⟨_,e⟩
theorem oldRead : soundRead Tape.lookup := by
  intro d i h _ r b p
  rw [d.lookup_eq] at h
  exact found (T31.Trial.Unit.all (q:=fun b => T31.Lanes.every (fun j =>
    d.translate.found (d.translate.atId i) b j) 3) h r p)
theorem oldPoint : soundPoint CornerKey.ok := by
  intro k h
  rw [CornerKey.ok,Bool.and_eq_true,G16.check_eq] at h
  exact ⟨h.1,fun x y z u v w a b c => T31.Fix.vx_sound x y z u v w a b c h.2⟩

def rowQ (d : Tape) (a : ℕ → ℕ) (r i : ℕ) :=
  Speed.field (Nat.shiftRight r (Speed.at64 (a i) 28)) (Nat.mul (d.atId i).n 96) 0
theorem sends_eq (d : Tape) (a : ℕ → ℕ) (r : ℕ) :
    sends d a r = fun i => (d.translate.atId i).onBoxes (d.translate.outgoing a (rowQ d a r) i) := by
  funext i
  rw [sends,boxes_eq]
  apply congrArg (d.translate.atId i).onBoxes
  funext b
  simp only [remit,T31.Trial.Tape.outgoing,T31.Lanes.Tilt.badge,T31.Lanes.Tilt.passEq,
    G16.verdict_eq,T31.Lanes.verdict,Lanes.proper,every_eq]
  rfl
theorem bill_sound {d : Tape} {m a : ℕ → ℕ} {i b : ℕ}
    (h : bill d m a i = true) (r : (d.translate.atId i).reject = false)
    (p : (d.translate.atId i).used b) : d.translate.lossT (d.translate.atId i) (a i) b := by
  change (d.atId i).reject = false at r
  change (if (d.atId i).split then b<8 else b=8) at p
  simp only [bill,r,Bool.false_or,Bool.and_eq_true] at h
  refine ⟨T31.Lanes.Tilt.test_ok h.1.1,?_⟩
  cases hs : (d.atId i).split with
  | false =>
    simp only [hs,Bool.false_eq_true,↓reduceIte] at p
    subst b
    exact ⟨.inr (T31.Lanes.Tilt.test_ok h.1.1),T31.Lanes.Tilt.bs_ok h.1.2⟩
  | true =>
    have u := h.2
    simp only [hs,↓reduceIte] at p
    simp only [hs,Bool.not_true,Bool.false_or,every_eq] at u
    have e := T31.Lanes.all_true u b p
    rw [Bool.and_eq_true] at e
    refine ⟨?_,T31.Lanes.Tilt.bs_ok e.1⟩
    have g := e.2
    split at g
    · exact .inl (T31.Lanes.all_true g)
    · exact .inr (T31.Lanes.Tilt.test_ok g)
end G16.Red
namespace G16.Red
open Trial Lanes
set_option maxRecDepth 8192
theorem sound {read : ReadCheck} {p : VertexCheck} (rd : soundRead read) (pt : soundPoint p)
    {d : Tape} {m a : ℕ → ℕ} {r : ℕ} {c : Points}
    (h : Checked read p d m a r c) (s : T31.Axes.Source) (cert : s.certified = true)
    (rails : T31.Trial.All (d.translate.rail s) 0 d.dim) :
    d.translate.PaidT s a (rowQ d a r) := by
  refine ⟨cert,rails,?_,?_,?_,?_,?_⟩
  · intro i hi z b hb
    have q := rd d i (h.loc.get i (by omega) (by rw [Nat.zero_add]; exact hi)) z
    rcases hb with u|rfl
    · exact q _ u
    cases t : (d.translate.atId i).split with
    | false => exact q 8 (by simp [T31.Trial.Unit.used,t])
    | true =>
      have u := h.up.get i (by omega) (by rw [Nat.zero_add]; exact hi)
      rw [d.above_eq,T31.Trial.Tape.above] at u
      simp only [t,Bool.not_true,Bool.false_or] at u
      exact found u
  · intro i hi z
    have u := h.ptr.get i (by omega) (by rw [Nat.zero_add]; exact hi)
    rw [c.refs_eq,T31.Trial.Points.refs] at u
    simp only [z,Bool.false_or] at u
    intro j hj
    have e := T31.Lanes.all_true u j hj
    rw [Bool.and_eq_true,Nat.blt_eq] at e
    let P (k : T31.Lanes.CornerKey) := T31.Lanes.roomWord k.v = true ∧
      T31.Lanes.Tilt.soundV k.x k.y k.z k.v
    change P (T31.Lanes.CornerKey.read (d.translate.atId i).a.N (d.translate.atId i).a.V j)
    rw [T31.Lanes.CornerKey.agree e.2]
    exact pt _ (h.pt.get _ (by omega) (by rw [Nat.zero_add]; exact e.1))
  · intro i hi z b hb
    exact bill_sound (h.cv.get i (by omega) (by rw [Nat.zero_add]; exact hi)) z hb
  · have g := h.tag
    rw [d.labels_eq,All,every_eq] at g
    exact g
  · have g := h.sent
    rw [sends_eq,All,every_eq] at g
    exact g
end G16.Red
