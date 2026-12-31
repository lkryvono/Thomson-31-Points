module
meta import T31Reader
public import T31.Search

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

namespace T31.Search
/- A view, in the sense of T28.Gen.Map, after relabeling the true completion so
   the next fresh vertex has index n. A Q bit identifies a covered direction
   of a dart. It does not record the third vertex. Lowercase h indexes a hole.
   A separate geometric argument must supply the cut on turn positions below. -/
structure Target where
  adj : Nat → Nat → Prop
  turn : Nat → Nat → Nat
  deg : Nat → Nat
  sym : ∀ {i j}, adj i j → adj j i
  degrees : ∀ v, v < 31 → 4 ≤ deg v ∧ deg v ≤ 8
  two : ∀ {a b u v w}, a ≠ b → adj a b →
    adj a u → adj b u → adj a v → adj b v → adj a w → adj b w →
    u = v ∨ u = w ∨ v = w

structure View where
  n : Nat
  dart : Nat → Nat → Prop
  hole : Nat → Nat → Prop
  drawn : Nat → Nat
  cap : Nat → Nat
  lab : Nat → Nat
  free : Nat → Prop

def View.adj (v : View) (a b : Nat) := v.dart a b ∨ v.dart b a

-- "free" is exact residual availability, so any unlabelled target vertex
-- (including an unborn one) witnesses availability of its final degree.
structure Real (t : Target) (v : View) : Prop where
  size : v.n ≤ 31
  dom : ∀ {x y}, v.dart x y → x < v.n ∧ y < v.n
  edge : ∀ {x y}, v.dart x y → t.adj x y
  exactLab : ∀ {x}, x < v.n → v.lab x ≠ 0 → v.lab x = t.deg x
  openLab : ∀ {x}, x < 31 → (v.n ≤ x ∨ v.lab x = 0) → v.free (t.deg x)
  bounded : ∀ {x}, x < v.n → v.drawn x ≤ t.deg x ∧ t.deg x ≤ v.cap x
  missing1 : ∀ {x y}, x < v.n → t.adj x y → ¬v.adj x y → v.drawn x + 1 ≤ t.deg x
  missing2 : ∀ {x y z}, x < v.n → y ≠ z → t.adj x y → t.adj x z →
             ¬v.adj x y → ¬v.adj x z → v.drawn x + 2 ≤ t.deg x

theorem Real.adj {t : Target} {v : View} (r : Real t v) {a b} (e : v.adj a b) :
    t.adj a b := e.elim (fun h => r.edge h) (fun h => t.sym (r.edge h))

theorem Real.new {t : Target} {v : View} (r : Real t v) {a c} (hc : v.n ≤ c) :
    ¬v.adj a c := by
  rintro (ad|ad)
  · exact Nat.not_lt_of_ge hc (r.dom ad).2
  · exact Nat.not_lt_of_ge hc (r.dom ad).1

theorem View.flip {v : View} {x y} : ¬v.adj x y → ¬v.adj y x :=
  fun h e => h (Or.symm e)

-- Only these geometric facts are used by the local choice proof.
-- They are obligations on the atlas and its boundary, not on the hint tape.
structure Corners (t : Target) (v : View) (a b l r c h : Nat) : Prop where
  base : v.dart b a
  ne : a ≠ b
  third : c = t.turn a b
  corner : c < 31 ∧ c ≠ a ∧ c ≠ b
  triang : l = r → c = l
  whereC : (c < v.n ∧ v.hole h c) ∨ c = v.n
  ac : t.adj a c
  bc : t.adj b c
  acOld : v.adj a c ↔ c = l
  bcOld : v.adj b c ↔ c = r
  earA : c = l → (∃ h', h' ≠ h ∧ v.hole h' a) ∨ v.drawn a = t.deg a
  earB : c = r → (∃ h', h' ≠ h ∧ v.hole h' b) ∨ v.drawn b = t.deg b

def closable (v : View) (h x : Nat) :=
  (∃ j, j ≠ h ∧ v.hole j x) ∨ v.drawn x = v.cap x ∨
    (v.lab x = 0 ∧ 4 ≤ v.drawn x ∧ v.drawn x ≤ 8 ∧ v.free (v.drawn x))

def commonBound (v : View) (a b : Nat) :=
  ∀ x y, v.adj a x → v.adj b x → v.adj a y → v.adj b y → x = y

-- Scalar counterpart of the three disjuncts and triangle override in branch31.
def choice (v : View) (a b l r c h : Nat) :=
  (l = r ∧ c = l) ∨ (l ≠ r ∧ commonBound v a b ∧ (
    (v.drawn a < v.cap a ∧ v.drawn b < v.cap b ∧
      ((c = v.n ∧ v.n < 31) ∨
       (v.hole h c ∧ c ≠ a ∧ c ≠ b ∧ ¬v.adj a c ∧ ¬v.adj b c ∧ v.drawn c + 2 ≤ v.cap c))) ∨
    (c = r ∧ ¬v.adj a c ∧ v.drawn a < v.cap a ∧ v.drawn c < v.cap c ∧ closable v h b) ∨
    (c = l ∧ ¬v.adj b c ∧ v.drawn b < v.cap b ∧ v.drawn c < v.cap c ∧ closable v h a)))

variable {t : Target} {v : View} {a b l r c h : Nat}

theorem canClose (R : Real t v) (hx : a < v.n)
    (e : (∃ j, j ≠ h ∧ v.hole j a) ∨ v.drawn a = t.deg a)
    (labCap : v.lab a ≠ 0 → v.cap a = v.lab a) : closable v h a := by
  rcases e with other|full
  · exact .inl other
  by_cases lab : v.lab a = 0
  · have small := Nat.lt_of_lt_of_le hx R.size
    obtain ⟨hl,hu⟩ := t.degrees _ small
    exact .inr (.inr ⟨lab, full.symm ▸ hl,full.symm ▸ hu, full.symm ▸ R.openLab small (.inr lab)⟩)
  · exact .inr (.inl (full.trans ((R.exactLab hx lab).symm.trans (labCap lab).symm)))

theorem available (R : Real t v) (hx : a < v.n)
    (ea : t.adj a c) (new : ¬v.adj a c) : v.drawn a < v.cap a :=
  Nat.le_trans (R.missing1 hx ea new) (R.bounded hx).2

theorem legalChildrenComplete (R : Real t v) (E : Corners t v a b l r c h)
    (labCap : ∀ x, v.lab x ≠ 0 → v.cap x = v.lab x) : choice v a b l r c h := by
  obtain ⟨hb,ha⟩ := R.dom E.base
  obtain ⟨hc,ca,cb⟩ := E.corner
  by_cases eq : l = r
  · exact .inl ⟨eq,E.triang eq⟩
  have old : ∀ x, v.adj a x → v.adj b x → x ≠ c := by
    rintro x x1 x2 rfl
    exact eq ((E.acOld.mp x1).symm.trans (E.bcOld.mp x2))
  refine .inr ⟨eq,?_,?_⟩
  · intro x y ax bx ay by'
    exact (t.two E.ne (t.sym (R.edge E.base)) (R.adj ax) (R.adj bx) (R.adj ay) (R.adj by') E.ac E.bc).resolve_right
      (fun z => z.elim (old x ax bx) (old y ay by'))
  by_cases left : c = l
  · have new : ¬v.adj b c := fun z => eq (left.symm.trans (E.bcOld.mp z))
    have used : c < v.n := Nat.lt_of_not_ge (fun hh => R.new hh (E.acOld.mpr left))
    exact .inr (.inr ⟨left,new,available R hb E.bc new,
      available R used (t.sym E.bc) (View.flip new),canClose R ha (E.earA left) (labCap a)⟩)
  have ac : ¬v.adj a c := fun z => left (E.acOld.mp z)
  by_cases right : c = r
  · have used : c < v.n := Nat.lt_of_not_ge (fun hh => R.new hh (E.bcOld.mpr right))
    exact .inr (.inl ⟨right,ac,available R ha E.ac ac,
      available R used (t.sym E.ac) (View.flip ac),canClose R hb (E.earB right) (labCap b)⟩)
  have bc : ¬v.adj b c := fun z => right (E.bcOld.mp z)
  refine .inl ⟨available R ha E.ac ac,available R hb E.bc bc,?_⟩
  rcases E.whereC with ⟨used,hole⟩|fresh
  · exact .inr ⟨hole,ca,cb,ac,bc,Nat.le_trans (R.missing2 used E.ne
      (t.sym E.ac) (t.sym E.bc) (View.flip ac) (View.flip bc)) (R.bounded used).2⟩
  · exact .inl ⟨fresh,fresh ▸ hc⟩

end T31.Search
