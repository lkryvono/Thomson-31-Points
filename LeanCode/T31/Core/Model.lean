module
meta import T31Reader
public import T31.Reach

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace T31.Search

-- The second field is the price lane, erased from payload when considering
-- a continuing state. Rows and masks are zero-based, unlike T28's View.
def test (v : Bits) (i : Nat) := ∃ h : i < 32, v ⟨i,h⟩ = true
def qCol (i : Nat) : Col :=
  ([.q0,.q1,.q2,.q3,.q4,.q5,.q6,.q7,.q8,.q9,.q10,.q11,.q12,.q13,.q14,.q15,.q16,.q17,.q18,.q19,.q20,.q21,.q22,.q23,.q24,.q25,.q26,.q27,.q28,.q29,.q30] : List Col).getD i .q0
def holeCol (i : Nat) : Col := ([.h0,.h1,.h2,.h3] : List Col).getD i .h0
def classCount (t : Tables31) : Nat → Nat
  | 4 => t.d4
  | 5 => t.d5
  | 6 => t.d6
  | 7 => t.d7
  | 8 => t.d8
  | _ => 0
def labelBit (t : Tables31) (p : Row) (x : Nat) : Nat → Prop
  | 4 => test (p .l4) x
  | 5 => test (p .l5) x
  | 6 => test (p .l6) x
  | 7 => test (p .l7) x
  | 8 => x = 0 ∧ t.d8 = 1
  | _ => False

-- No choice of a particular numbering of unborn vertices is built into
-- the meaning. The supplied family can include every relabeling of a target.
structure Encoded (t : Tables31) (p : Row) (v : View) : Prop where
  rows : ∀ i j, v.dart i j ↔ i < 31 ∧ j < 31 ∧ test (p (qCol i)) j
  used : ∀ i, i < v.n ↔ ∃ j, v.adj i j
  holes : ∀ k j, v.hole k j ↔ k < 4 ∧ j < 31 ∧ test (p (holeCol k)) j
  labels : ∀ i g, g ≠ 0 → (v.lab i = g ↔ labelBit t p i g)
  known : ∀ i, v.lab i ≠ 0 → v.cap i = v.lab i
  residual : ∀ i, i < v.n → v.lab i = 0 →
    (test (p .cap6) i ∧ v.cap i = 6) ∨ (¬test (p .cap6) i ∧ v.cap i = 7)
  quota : ∀ g, v.free g ↔
    ((List.range v.n).filter (fun i => v.lab i == g)).length < classCount t g
  degree : ∀ i, i < v.n → ∃ neighbors : List Nat,
    neighbors.Nodup ∧ (∀ j, j ∈ neighbors ↔ v.adj i j) ∧ v.drawn i = neighbors.length

def Possible (t : Tables31) (fam : Target → Prop) : Meaning :=
  fun p => ∃ T v, fam T ∧ Real T v ∧ Encoded t p v

def One (b : Bits) (i : Nat) := ∀ j, test b j ↔ i = j

structure AtEdge (v : View) (e : Edge) (a b l r h : Nat) : Prop where
  left : One e.1 a
  right : One e.2.1 b
  whichHole : One e.2.2 h
  leftNeighbor : ∀ j, j = l ↔ v.hole h j ∧ v.dart a j ∧ ¬v.dart j a
  rightNeighbor : ∀ j, j = r ↔ v.hole h j ∧ v.dart j b ∧ ¬v.dart b j

def Extendible (t : Tables31) (fam : Target → Prop) : Compatible :=
  fun p e c => ∃ T v a b l r h, fam T ∧ Real T v ∧ Encoded t p v ∧
    AtEdge v e a b l r h ∧ Corners T v a b l r c h

-- Atlas extension and the packed-to-scalar comparison are deliberately
-- distinct. The latter must handle *every* legal candidate of the view.
structure ChoiceBridge (t : Tables31) (fam : Target → Prop) (s : Run31) : Prop where
  turn : ∀ i, Live (startsOf s).active i → Possible t fam (payload (beforeBranch s) i) →
    ∃ c, Extendible t fam (payload (beforeBranch s) i) (edge t s i) c
  mask : ∀ i, Live (startsOf s).active i → ∀ v a b l r h c,
    Encoded t (payload (beforeBranch s) i) v → AtEdge v (edge t s i) a b l r h →
    c < 31 → choice v a b l r c h → allowedAt t s i c

theorem candidateOfBridge {t : Tables31} {fam : Target → Prop} {s : Run31}
    (bridge : ChoiceBridge t fam s) : Candidate (Possible t fam) (Extendible t fam) t s := by
  intro i hi real
  obtain ⟨c,ext⟩ := bridge.turn i hi real
  have save := ext
  obtain ⟨T,v,a,b,l,r,h,_,R,E,edge,corner⟩ := ext
  have legal := legalChildrenComplete R corner E.known
  exact ⟨c,corner.corner.1,save,bridge.mask i hi v a b l r h c E edge corner.corner.1 legal⟩

-- P13/P16. Table admissibility for each relevant completion includes
-- corrections, partial-label choices and the profile-specific lane cap.
def StarWitness {T : Target} (p : Prices T) :=
  ∃ (lane : Nat) (centers : List Nat) (q : Nat → Nat),
    lane < 4 ∧ centers.Nodup ∧ (∀ i ∈ centers, i < 31) ∧
    (∀ i ∈ centers, q i ≤ p.fee lane i) ∧ 10000000 < (centers.map q).sum

theorem retireStar {t : Tables31} {fam : Target → Prop} {z : State31}
    (prices : ∀ T, fam T → Prices T)
    (charged : ∀ i T v, Live z.dying i → ∀ h : fam T, Real T v → Encoded t (payload z i) v →
      StarWitness (prices T h)) : NoPayment (Possible t fam) z z.dying := by
  rintro i ⟨T,v,ht,r,e⟩ live
  obtain ⟨_,_,_,valid,nd,bound,cost,sum⟩ := charged i T v live ht r e
  exact priceStop (prices T ht) valid nd bound cost sum

theorem cleanRoot (x : Nat) : Clean (root31 x) := by
  intro c
  have bit (z : Nat) : Supported 4294967295 (Nat.land z 4294967295) := by
    intro b hb
    change (z &&& 4294967295).testBit b = false
    simp [hb]
  cases c <;> first | exact bit _ | exact fun _ _ => Nat.zero_testBit _

theorem conditionalExclusion (t : Tables31) (b : Size31) (d : Data31) (fam : Target → Prop)
    (ok : check31 t b d = 0)
    (turns : ∀ n, n < b.levels → ChoiceBridge t fam (levels31 t d n))
    (advance : ∀ n, n < b.levels →
      ApplyOne (Possible t fam) (Extendible t fam) t (levels31 t d n))
    (faces : ∀ n, n < b.levels → let z := output t (levels31 t d n);
      NoPayment (Possible t fam) z z.paid)
    (prices : ∀ T, fam T → Prices T)
    (charged : ∀ n, n < b.levels → let z := output t (levels31 t d n);
      ∀ i T v, Live z.dying i → ∀ h : fam T, Real T v → Encoded t (payload z i) v →
        StarWitness (prices T h)) :
    ¬ Possible t fam (payload (root31 d.root) 0) := by
  intro root
  have live : Live (root31 d.root).active 0 := by
    intro j hj
    change (2^32-1 : Nat).testBit (32*0+j) = true
    rw [Nat.testBit_two_pow_sub_one,Nat.mul_zero,Nat.zero_add]
    exact decide_eq_true hj
  have result := replaySound (Possible t fam) (Extendible t fam) t b d ok
    (fun n hn => candidateOfBridge (turns n hn)) advance faces
    (fun n hn => retireStar prices (charged n hn))
  exact result ⟨cleanRoot _,0,live,root⟩

end T31.Search
