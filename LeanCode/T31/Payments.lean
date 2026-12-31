module
meta import T31Reader
public import T31.Archive
public import T31.Wide

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace T31.Search
open Net

theorem billSticky (t : Tables31) (y : State31) (x : Star31) (a : Move31)
    (ok : (bill31 t y x a).bad = 0) : y.bad = 0 := by
  let L {u v : Nat} (h : Nat.lor u v = 0) : u = 0 := (Nat.or_eq_zero_iff.mp h).1
  exact L (L (L (L (L (L (L (L (L (L (L (L (L (L (L (L (L (L ok)))))))))))))))))

theorem inMask {x n k : Nat} (ok : Nat.xor x (mask31 (Nat.mul 32 n)) = 0)
    (live : Live x k) : k < n := by
  have eq : x = (1 <<< (32*n)) - 1 := xorOK ok
  have bit := live 0 (by decide)
  rw [eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one] at bit
  have := of_decide_eq_true bit
  omega

noncomputable section

def packedFolds (s : Run31) (route stages : Nat) :=
  down31 (take true s.archive) (ones31 s.slots) route stages
def grouped (s : Run31) (b : Size31) (d : Data31) :=
  let u := down31 (take false s.archive) (ones31 s.slots) d.down b.compress
  up31 u (ones31 b.terms) d.up b.expand
def spreadStars (p : State31) (b : Size31) :=
  fill31 p (Nat.mul (ones31 b.terms) 4294967295) b.spread

def billInputs (b : Size31) (d : Data31) : Star31 :=
  let bits := Nat.shiftLeft b.terms 5
  let o := ones31 b.terms
  let a := Nat.mul o 4294967295
  let x := d.bill
  let x₁ := Nat.shiftRight x bits
  let x₂ := Nat.shiftRight x₁ bits
  let x₃ := Nat.shiftRight x₂ bits
  ⟨b.terms, o, Nat.land x a, Nat.land x₁ a, Nat.land x₂ a, Nat.land x₃ a⟩

def computeBill (t : Tables31) (b : Size31) (d : Data31) (p : State31) :=
  bill31 t (spreadStars p b) (billInputs b d) ⟨p.active,0⟩

-- A local assertion for the star checker on compacted group heads.
-- It contains no archive, search history, routing witnesses or price theorem.
def StarLocal (t : Tables31) (fam : Target → Prop) (allowed : KeyMeaning)
    (b : Size31) (d : Data31) (p : State31) : Prop :=
  Clean p → (computeBill t b d p).bad = 0 →
    NarrowKeys b.terms (computeBill t b d p).key ∧
    ∀ k row T v, Live p.active k → agreesAt row p k → fam T → Real T v → Encoded t row v →
      Charged allowed b d (computeBill t b d p).key T

-- A separate local assertion for the fold checker on its prefix of maps.
def FaceLocal (t : Tables31) (fam : Target → Prop) (costs tape cuts : Nat) (p : State31) :=
  Clean p → p.active = mask31 (32*cuts) → payWide (faceTable31 costs) p tape cuts = 0 →
  ∀ k row, k < cuts → agreesAt row p k → ¬Possible t fam row

theorem activeGrouped {t : Tables31} {b : Size31} {d : Data31} {s : Run31}
    (ok : (price31 t b d s).bad = 0) : (grouped s b d).bad = 0 := by
  have eq : (computeBill t b d (grouped s b d)).bad = 0 := ok
  have h := billSticky t (spreadStars (grouped s b d) b) (billInputs b d)
    ⟨(grouped s b d).active,0⟩ eq
  exact (fill_ok (grouped s b d) (Nat.mul (ones31 b.terms) 4294967295) b.spread h).1

theorem groupTracks (s : Run31) (b : Size31) (d : Data31) :
    Tracks (take false s.archive) (grouped s b d) :=
  (down_ok (take false s.archive) s.slots d.down b.compress).trans
    (up_ok _ b.terms d.up b.expand)

theorem foldTracks (s : Run31) (route stages : Nat) :
    Tracks (take true s.archive) (packedFolds s route stages) :=
  down_ok (take true s.archive) s.slots route stages

theorem coverage {t : Tables31} {b : Size31} {d : Data31} {fam : Target → Prop}
    {route stages costs tape cuts : Nat}
    (all : FitsAll t d b.levels)
    (face : FaceLocal t fam costs tape cuts (packedFolds (levels31 t d b.levels) route stages))
    (ok : checkWide t b d costs route stages cuts tape = 0) :
    ∀ n, n < b.levels → let z := output t (levels31 t d n);
      NoPayment (Possible t fam) z z.paid := by
  let s := levels31 t d b.levels
  let p := packedFolds s route stages
  have good : Nat.lor (Nat.lor p.bad (Nat.xor p.active (mask31 (Nat.mul 32 cuts))))
      (payWide (faceTable31 costs) p tape cuts) = 0 := (Nat.or_eq_zero_iff.mp ok).2
  obtain ⟨first,endCheck⟩ := Nat.or_eq_zero_iff.mp good
  obtain ⟨zero,mask⟩ := Nat.or_eq_zero_iff.mp first
  have clean : Clean p := ((foldTracks s route stages zero).2 (takeClean _ _)).1
  intro n hn z i possible flag
  have seen := recorded (fold:=true) (i:=i) all hn flag
  obtain ⟨k,live,e⟩ := exported seen (foldTracks s route stages) zero
  exact face clean (xorOK mask) endCheck k _ (inMask mask live) e possible

theorem billEq (t : Tables31) (b : Size31) (d : Data31) (s : Run31) :
    computeBill t b d (grouped s b d) = price31 t b d s := rfl

theorem accounted {t : Tables31} {b : Size31} {d : Data31} {fam : Target → Prop}
    {allowed : KeyMeaning} {s : Run31}
    (bill : (price31 t b d s).bad = 0)
    (star : StarLocal t fam allowed b d (grouped s b d)) :
    NarrowKeys b.terms (price31 t b d s).key ∧
    ∀ row T v, Receipt false row s.archive → fam T → Real T v → Encoded t row v →
      Charged allowed b d (price31 t b d s).key T := by
  have zero := activeGrouped bill
  have clean := ((groupTracks s b d zero).2 (takeClean _ _)).1
  have step := star clean
  rw [billEq] at step
  obtain ⟨small,charge⟩ := step bill
  refine ⟨small,fun row T v seen ht r e => ?_⟩
  obtain ⟨k,live,same⟩ := exported seen (groupTracks s b d) zero
  exact charge k _ T v live same ht r e

end
end T31.Search
