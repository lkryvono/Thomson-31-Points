module
meta import T31Reader
public import T31.Room

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Packed

structure Marked (T : Target) (i n : Nat) (u : Sweep) : Prop where
  label : ∀ g, 4≤g → g≤7 → ∀ j, j<32 → bit (u.lab g) i j = true → j<n ∧ T.deg j=g
  pending : ∀ j, j<32 → (bit u.rem i j = true ↔ j<n ∧ T.deg j≤7 ∧ bit (u.lab (T.deg j)) i j=false)

structure InputPass (d : Edit) (t : Tables31) (T : Target) (i n : Nat) : Prop where
  hi : i<d.w
  small : n≤31
  profile : Quotas T t
  start : Marked T i n (d.init t)
  upper : ∀ j, j<n → ∀ g, 4≤g → g≤7 → bit (d.D2 g) i j = true → g≤T.deg j
  clear : ∀ j, j<31 → bit (d.firstBad t) i j = false

structure StageOK (d : Edit) (t : Tables31) (T : Target) (i n k : Nat) (u : Sweep) : Prop where
  labels : Marked T i n u
  original : ∀ j, j<32 → bit u.rem i j=true → bit (d.init t).rem i j=true
  bound : ∀ j, j<32 → bit u.rem i j=true → bit u.top i j=true → T.deg j≤k
  clear : ∀ j, j<31 → bit u.bad i j=false

variable {T : Target} {t : Tables31} {d : Edit} {i n g j : Nat} {u : Sweep}
theorem Marked.sound (m : Marked T i n u) (small : n≤31) (lo : 4≤g) (hg : g≤7) :
    SoundSet T i (u.lab g) g := by
  intro k hk bit
  obtain ⟨le,eq⟩ := m.label _ lo hg k hk bit
  exact ⟨by omega,eq⟩

theorem StageOK.start (p : InputPass d t T i n) : StageOK d t T i n 7 (d.init t) :=
  ⟨p.start,fun _ _ h => h,fun j hj h _ => ((p.start.pending j hj).mp h).2.1,p.clear⟩

theorem needParts (d : Edit) (t : Tables31) (u : Sweep) (g i j : Nat) :
    bit (d.need t u g) i j = true ↔
      ((bit u.rem i j=true ∧ bit u.top i j=true) ∧ bit (d.remaining t g) i j=true) ∧
        bit (d.lower t g) i j=false := by
  rw [Edit.need,cutBit,andBit,andBit]

namespace StageOK
variable (p : InputPass d t T i n) (s : StageOK d t T i n g u) (lo : 4≤g) (hg : g≤7)
include p s lo hg

theorem forced (hj : j<32) (add : bit (d.need t u g) i j=true) : j<n ∧ T.deg j=g := by
  obtain ⟨⟨⟨rem,top⟩,_⟩,stop⟩ := (needParts _ _ _ _ _ _).mp add
  obtain ⟨jn,seven,unlab⟩ := (p.start.pending j hj).mp (s.original j hj rem)
  have j31 := Nat.lt_of_lt_of_le jn p.small
  have four := (T.degrees _ j31).1
  have le := s.bound _ hj rem top
  by_cases q : T.deg j=g
  · exact ⟨jn,q⟩
  have room := (p.start.sound p.small four seven).space p.profile j31 rfl unlab
  have offer : bit (d.remaining t (T.deg j)) i j=true :=
    (roomBit p.profile.prof p.hi hj _ _).mpr room
  have low : bit (d.lower t g) i j=true := by
    let k := T.deg j-4
    have e : k+4=T.deg j := by unfold k; omega
    rw [Edit.lower,aggBit (by omega)]
    refine ⟨k,by omega,?_⟩
    rw [andBit,e,flipBit p.hi hj,Bool.eq_false_iff]
    refine ⟨offer,fun b => ?_⟩
    have := p.upper j jn (k+5) (by omega) (by omega) b
    omega
  rw [stop] at low
  contradiction

theorem relabel : Marked T i n (d.advance t u g) := by
  constructor
  · intro k lk hk j hj b
    change bit (if k=g then u.lab g ||| d.need t u g else u.lab k) i j=true at b
    split at b
    next eq =>
      subst k
      rcases (orBit _ _ _ _).mp b with old|new
      · exact s.labels.label _ lo hg j hj old
      · exact s.forced p lo hg hj new
    next => exact s.labels.label _ lk hk j hj b
  · intro j hj
    change bit (cut u.rem (d.need t u g)) i j=true ↔ _ ∧ _ ∧
      bit (if T.deg j=g then u.lab g ||| d.need t u g else u.lab (T.deg j)) i j=false
    rw [cutBit,s.labels.pending j hj]
    by_cases q : T.deg j=g
    · rw [if_pos q,q]
      simp only [Bool.eq_false_iff,Ne,orBit]
      grind
    · have a : bit (d.need t u g) i j=false :=
        Bool.eq_false_iff.mpr (fun b => q (s.forced p lo hg hj b).2)
      simp only [if_neg q,a,and_true]
end StageOK
end T31.Search.Packed
