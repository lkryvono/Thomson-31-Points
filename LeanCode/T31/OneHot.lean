module
meta import T31Reader
public import T31.Insert
public import T31.Options

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed
variable {d : Edit} {t : Tables31} {v : View} {w x y i j k a b l r h : Nat}

theorem pointOne (p : Point x i a) (ha : a<31) : One (bitsAt x i) a := by
  intro j
  constructor
  · rintro ⟨le,q⟩
    exact (p j le).mp q
  · rintro rfl
    exact ⟨by omega,(p _ (by omega)).mpr rfl⟩

theorem singlePoint (hi : i<w) (sm : Small w x)
    (few : bit (many w x) i 0=false) (hit : bit (flip w (nz w x)) i 0=false) :
    ∃ k, k<31 ∧ Point x i k := by
  have taken : bit (nz w x) i 0=true := by
    rw [Bool.eq_false_iff,Ne,flipBit hi (by decide)] at hit
    cases e : bit (nz w x) i 0 <;> simp_all
  obtain ⟨k,hk,h⟩ := (nonzeroIff hi (by decide) sm).mp taken
  refine ⟨k,?_,?_⟩
  · by_cases eq : k=31
    · rw [eq,smallBit sm hi] at h
      contradiction
    omega
  · intro j hj
    constructor
    · intro w
      rw [Bool.eq_false_iff,Ne,manyBit sm hi (by decide)] at few
      have n1 : ¬ j<k := fun e => few ⟨k,hk,h,j,e,w⟩
      have n2 : ¬ k<j := fun e => few ⟨j,hj,w,k,e,h⟩
      omega
    · rintro rfl
      exact h

theorem holesPoint (hi : i<w) (x : Nat) :
    Small w (Words.hole w x) ∧ ∀ k, k<32 → bit (Words.hole w x) i k=true → k<4 := by
  have m : Small w (ones31 w*15) := by
    intro k hk
    rw [laneRepeat hk (by decide)]
    decide
  refine ⟨lowAndR _ m,?_⟩
  intro k hk hit
  have y := ((andBit _ _ _ _).mp hit).2
  rw [repeatBit hi hk (by decide)] at y
  have eq : ∀ k : Fin 32, (15:Nat).testBit k.val=true → k.val<4 := by decide
  exact eq ⟨k,hk⟩ y

theorem unsetOr : bit (x ||| y) i j=false ↔ bit x i j=false ∧ bit y i j=false := by
  simp only [bit,Nat.testBit_or,Bool.or_eq_false_iff]

structure EdgeBits (d : Edit) (i : Nat) : Prop where
  endpoints : ∀ j, j<32 → bit (cut (d.a ||| d.b) d.wh) i j = false
  base : ∀ j, j<32 → bit (cut d.b (cut (d.back d.a) (d.out d.a))) i j=false
  single : ∀ x, x=d.a ∨ x=d.b ∨ x=d.h ∨ x=d.lt ∨ x=d.rt →
    bit (many d.w x) i 0=false ∧ bit (flip d.w (nz d.w x)) i 0=false

theorem atCheck (hi : i<d.w) (ok : d.checkEdge = 0) : EdgeBits d i := by
  have q (j : Nat) (hj : j<32) := show bit d.checkEdge i j=false from
    ok.symm ▸ (show bit 0 i j=false from Nat.zero_testBit _)
  unfold Edit.checkEdge at q
  have active (j : Nat) (hj : j<32) : bit (Words.rep d.w) i j=true := inWidth hi j hj
  simp only [bit] at q active
  have marker (j : Nat) (hj : j<32) := q j hj
  suffices ∀ j, j<32 → bit (many d.w d.a ||| many d.w d.b ||| many d.w d.h |||
      flip d.w (nz d.w d.a) ||| flip d.w (nz d.w d.b) ||| flip d.w (nz d.w d.h) |||
      cut (d.a ||| d.b) d.wh ||| cut d.b (cut (d.back d.a) (d.out d.a)) |||
      many d.w d.lt ||| many d.w d.rt ||| flip d.w (nz d.w d.lt) ||| flip d.w (nz d.w d.rt)) i j=false by
    simp only [unsetOr] at this
    constructor
    · exact fun j hj => (this j hj).1.1.1.1.1.2
    · exact fun j hj => (this j hj).1.1.1.1.2
    · have h := this 0 (by decide)
      intro x hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> clear this marker q active <;> grind
  intro j hj
  have e := marker j hj
  rw [Nat.testBit_and,active _ hj,Bool.true_and] at e
  exact e

end T31.Search.Packed
