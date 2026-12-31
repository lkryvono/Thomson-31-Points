module
meta import T31Reader
public import T31.NextView
public import T31.Split
public import T31.Post

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed
noncomputable section

variable {T : Target} {t : Tables31} {d : Edit} {v : View} {z : State31}
  {i j a b l r c h m k code g : Nat}

theorem testHole (hk : k<4) (hj : j<31) :
    test (payload z i (holeCol k)) j ↔ bit (holes z k) i j=true := by
  have q : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases q with rfl|rfl|rfl|rfl <;> exact ⟨fun ⟨_,u⟩ => u,fun u => ⟨by omega,u⟩⟩

theorem capRead (px : extra z = extras d t code) (hj : j<31) :
    test (payload z i .cap6) j ↔ bit (d.ceiling t) i j=true := by
  have eq : z.cap6 = d.ceiling t := congrArg Extras.cap px
  rw [←eq]
  exact ⟨fun ⟨_,u⟩ => u,fun u => ⟨by omega,u⟩⟩

theorem labelRead (px : extra z = extras d t code) (lo : 4≤g) (hg : g≤7) :
    (j<32 ∧ bit ((d.finish t).lab g) i j=true) ↔ labelBit t (payload z i) j g := by
  have q : g=4 ∨ g=5 ∨ g=6 ∨ g=7 := by omega
  rcases q with rfl|rfl|rfl|rfl
  · have eq : z.l4 = (d.finish t).lab 4 := congrArg Extras.l4 px
    rw [←eq]
    exact ⟨fun ⟨e,u⟩ => ⟨e,u⟩,fun ⟨e,u⟩ => ⟨e,u⟩⟩
  · have eq : z.l5 = (d.finish t).lab 5 := congrArg Extras.l5 px
    rw [←eq]
    exact ⟨fun ⟨e,u⟩ => ⟨e,u⟩,fun ⟨e,u⟩ => ⟨e,u⟩⟩
  · have eq : z.l6 = (d.finish t).lab 6 := congrArg Extras.l6 px
    rw [←eq]
    exact ⟨fun ⟨e,u⟩ => ⟨e,u⟩,fun ⟨e,u⟩ => ⟨e,u⟩⟩
  · have eq : z.l7 = (d.finish t).lab 7 := congrArg Extras.l7 px
    rw [←eq]
    exact ⟨fun ⟨e,u⟩ => ⟨e,u⟩,fun ⟨e,u⟩ => ⟨e,u⟩⟩

theorem outsideLabel {p : Row} (b : ¬(4≤g ∧ g≤8)) : ¬labelBit t p j g := by
  unfold labelBit
  split <;> first | omega | exact id

namespace Visit
variable (f : Visit d i t v T a b l r c h)
include f

theorem postLabels (fin : Finished T v a b l r c h) (px : extra z = extras d t code)
    (j g : Nat) (nz : g≠0) :
    assigned T i (size v c) (d.finish t) j=g ↔ labelBit t (payload z i) j g := by
  by_cases range : 4≤g ∧ g≤8
  · by_cases eq : g=8
    · subst g
      exact (f.correctEight j).trans (f.valid.labels j 8 nz)
    · exact (matchLabel (f.inputPass fin).finish.labels f.sizeLe range.1
        (by omega)).trans (labelRead px range.1 (by omega))
  · refine iff_of_false (fun q => ?_) (outsideLabel range)
    obtain ⟨inS,e⟩ := truthful T i (size v c) (d.finish t) j (q.symm ▸ nz)
    exact range ((q.symm.trans e).symm ▸ T.degrees _ (Nat.lt_of_lt_of_le inS f.sizeLe))

theorem postEncoded (fin : Finished T v a b l r c h)
    (tidy : Tidy d.s) (sh : Small d.w d.h)
    (qu : ∀j,j<31 → rows z j=d.put j)
    (qh : ∀k,k<4 → holes z k=d.insert m k)
    (px : extra z = extras d t code) :
    Encoded t (payload z i) (child d i t v T a b l r c h m) := by
  let lab := assigned T i (size v c) (d.finish t)
  refine ⟨?_,f.postUsed,?_,f.postLabels fin px,?_,?_,fun _ => Iff.rfl,fun _ e => f.made e⟩
  · intro j k
    change putDart v a b c j k ↔ _
    have same (hj : j<31) (hk : k<31) :
        test (payload z i (qCol j)) k ↔ putDart v a b c j k := by
      rw [testRow _ _ _ _ hj (by omega),qu _ hj,f.putAt hj hk]
    constructor
    · intro p
      have hj := Nat.lt_of_lt_of_le (f.postDom p).1 f.sizeLe
      have hk := Nat.lt_of_lt_of_le (f.postDom p).2 f.sizeLe
      exact ⟨hj,hk,(same hj hk).mpr p⟩
    · rintro ⟨hj,hk,p⟩
      exact (same hj hk).mp p
  · intro k j
    change inserted v a b l r c h (Arc m i) k j ↔ _
    have same (hk : k<4) (hj : j<31) :
        test (payload z i (holeCol k)) j ↔ inserted v a b l r c h (Arc m i) k j := by
      rw [testHole hk hj,qh _ hk,f.insertAt tidy sh hk hj]
    exact ⟨fun p => ⟨p.1,p.2.1,(same p.1 p.2.1).mpr p⟩,fun p => (same p.1 p.2.1).mp p.2.2⟩
  · intro j h
    change ceilingAt lab i (d.ceiling t) j = lab j
    exact if_neg h
  · intro j hj un
    have low := Nat.lt_of_lt_of_le hj f.sizeLe
    change lab j=0 at un
    change (_ ∧ ceilingAt lab i (d.ceiling t) j=6) ∨ (_ ∧ ceilingAt lab i (d.ceiling t) j=7)
    rw [capRead px low,ceilingAt,if_pos un]
    cases e : bit (d.ceiling t) i j <;> simp

theorem postCaps (fin : Finished T v a b l r c h) (px : extra z = extras d t code) :
    CapInside (payload z i) (child d i t v T a b l r c h m) := by
  intro j hj no
  rw [capRead px hj,f.noSpare fin hj no]
  decide
end Visit
end
end T31.Search.Packed
