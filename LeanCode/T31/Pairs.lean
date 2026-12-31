module
meta import T31Reader
public import T31.Visit

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed
variable {T : Target} {t : Tables31} {d : Edit} {v : View} {i j a b l r c h x y z u k : Nat}

theorem fewPair (hi : i<d.w) (hj : j<32) (sx : Small d.w x) (sx' : Neighbors T i x a)
    (sy' : Neighbors T i y b) (ne : a≠b) (edge : T.adj a b) : bit (d.badPair x y) i j=false := by
  have both (m : Nat) (hm : m<32) (e : bit (x &&& y) i m=true) : T.adj a m ∧ T.adj b m := by
    obtain ⟨hit,other⟩ := (andBit _ _ _ _).mp e
    exact ⟨(sx' m hm hit).2,(sy' m hm other).2⟩
  rw [Edit.badPair,Bool.eq_false_iff,Ne,threeBit (lowAnd sx _) hi hj]
  rintro ⟨w,hw,qw,k,hk,qk,m,hm,qm⟩
  obtain ⟨wa,wb⟩ := both w hw qw
  obtain ⟨ka,kb⟩ := both k (by omega) qk
  obtain ⟨ma,mb⟩ := both m (by omega) qm
  have := T.two ne edge wa wb ka kb ma mb
  omega

theorem noSelect (hi : i<d.w) (hj : j<32) (blank : ∀ k, k<32 → bit x i k≠true) :
    bit (d.nbr x) i j=false := by
  rw [Edit.nbr,Edit.out,Edit.back,Bool.eq_false_iff,Ne,orBit,
      selBit hi (by decide) hj,selBit hi (by decide) hj]
  rintro (⟨k,hk,h,_⟩|⟨k,hk,h,_⟩) <;> exact blank k (by omega) h

theorem zeroPair (hi : i<d.w) (hj : j<32) (sx : Small d.w x)
    (blank : ∀ k, k<32 → bit x i k=false) (y : Nat) :
    bit (d.badPair x y) i j=false := by
  rw [Edit.badPair,Bool.eq_false_iff,Ne,threeBit (lowAnd sx _) hi hj]
  rintro ⟨w,hw,qw,_⟩
  rw [andBit,blank _ hw] at qw
  exact Bool.false_ne_true qw.1

namespace Visit
variable (f : Visit d i t v T a b l r c h)
include f

theorem noCross (hj : j<32) (key : Point y i k) (part : Neighbors T i x u)
    (ne : u≠c) (edge : T.adj u c) (base : T.adj u k) (other : T.adj c k) :
    bit (d.cross x y) i j=false := by
  let z := cut (x &&& d.C) y
  have used (p : Nat) (hp : p<32) (e : bit z i p=true) :
      p<31 ∧ T.adj u p ∧ T.adj c p ∧ k≠p := by
    rw [show z=cut (x &&& d.C) y from rfl,cutBit,andBit,Bool.eq_false_iff,Ne,key p hp] at e
    obtain ⟨le,eu⟩ := part p hp e.1.1
    exact ⟨le,eu,(f.nC p hp e.1.2).2,e.2⟩
  have sm := smallNbr (d:=d) f.small z
  rw [Edit.cross,Bool.eq_false_iff,Ne,orBit]
  by_cases q : ∃ p, p<32 ∧ bit z i p=true
  · obtain ⟨p,hp,e⟩ := q
    obtain ⟨p31,up,cp,kp⟩ := used _ hp e
    have pt : Point z i p := by
      intro m hm
      constructor
      · intro set
        obtain ⟨_,um,cm,km⟩ := used _ hm set
        exact ((T.two ne edge base other up cp um cm).resolve_left kp).resolve_left km
      · rintro rfl
        exact e
    have pu : p≠u := by rintro rfl; exact f.proper.irreflexive p p31 up
    have pc : p≠c := by rintro rfl; exact f.proper.irreflexive p p31 cp
    have n := f.nbrs p31 pt
    rintro (a|a)
    · exact Bool.eq_false_iff.mp (fewPair (d:=d) f.hi hj sm n part pu (T.sym up)) a
    · exact Bool.eq_false_iff.mp (fewPair (d:=d) f.hi hj sm n f.nC pc (T.sym cp)) a
  · have all (p : Nat) (hp : p<32) : bit (d.nbr z) i p=false :=
      noSelect (d:=d) f.hi hp (fun v hv h => q ⟨v,hv,h⟩)
    rintro (a|a)
    · exact Bool.eq_false_iff.mp (zeroPair (d:=d) f.hi hj sm all x) a
    · exact Bool.eq_false_iff.mp (zeroPair (d:=d) f.hi hj sm all d.C) a

theorem noPairs (hj : j<32) : bit d.pairs i j=false := by
  have ab := f.real.edge f.co.base
  have ac := Ne.symm f.co.corner.2.1
  have bc := Ne.symm f.co.corner.2.2
  simp only [Edit.pairs,Bool.eq_false_iff,Ne,orBit,andBit,
    fewPair (d:=d) f.hi hj f.lowA f.nA f.nB f.co.ne (T.sym ab),
    fewPair (d:=d) f.hi hj f.lowA f.nA f.nC ac f.co.ac,
    fewPair (d:=d) f.hi hj f.lowB f.nB f.nC bc f.co.bc,
    f.noCross hj f.pb f.nA ac f.co.ac (T.sym ab) (T.sym f.co.bc),
    f.noCross hj f.pa f.nB bc f.co.bc ab (T.sym f.co.ac),
    Bool.false_eq_true,and_false,or_false,not_false_eq_true]
end Visit
end T31.Search.Packed
