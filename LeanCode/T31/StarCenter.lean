module
meta import T31Reader
public import T31.StarWord

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

variable {a : Job} {k i j g c x l : Nat} {T : Target} {v : View} {row : Row}
namespace Sound
variable (C : Sound a)
include C

theorem nbrSmall (x : Nat) : Small a.w (a.nbr x) := by
  apply lowSel (by decide)
  intro j hj
  apply lowOr _ (revsLow _ _ j (by omega))
  rw [rows,if_pos hj]
  exact smallFrom fun i _ => C.strip.1 j hj i

theorem currSmall (j : Nat) : Small a.w (a.curr j) := by
  match j with
  | 0 => exact C.first
  | 1 => exact C.second
  | j+2 => exact lowCut (lowAnd (C.nbrSmall _) _) _

theorem seenSmall (j : Nat) : Small a.w (a.seen j) := by
  induction j with
  | zero => exact Clear.zero.small _
  | succ j ih =>
    rw [Job.seenStep]
    exact lowOr ih (lowAndR _ (C.currSmall j))

theorem prize (hi : i<a.w) : lane a.h i≠0 := by
  have sm : Small a.w a.h := by rw [C.height];exact countSmall _ _
  have g : bit (flip a.w (nz a.w a.h)) i 0 = false := by rw [C.pos,bit,Nat.zero_testBit]
  rw [Bool.eq_false_iff,Ne,flipBit hi (by decide),testNZ hi (by decide) sm] at g
  rw [Bool.not_eq_false,decide_eq_true_eq] at g
  exact g
end Sound

namespace Reads
variable (p : Reads a i T v row)
include p

theorem readNbr (hx : x<31) (pt : Point l i x) (hj : j<31) :
    bit (a.nbr l) i j=true ↔ v.adj x j := by
  rw [Job.nbr,selOne p.width (by decide) (by omega) hx
    (fun z hz => (pt _ (by omega)).trans eq_comm),p.adjRead hx hj]

theorem heightEq (e : Entry a k i c) : v.lab c=T.deg c ∧ lane a.h i=T.deg c := by
  have h : lane a.h i = if v.lab c=0 then 0 else v.lab c-4+4 :=
    p.letterValue p.ok.chosenLow e.lt e.point (by decide)
  have ne : v.lab c≠0 := by
    intro z
    exact p.ok.prize p.width (h.trans (if_pos z))
  have eq := p.proper.real.exactLab (p.proper.occ _ ne) ne
  have bd := T.degrees _ e.lt
  rw [if_neg ne] at h
  exact ⟨eq,by omega⟩

theorem drawnEq (e : Entry a k i c) : v.drawn c=T.deg c := by
  have ne : v.lab c≠0 := by have := (p.heightEq e).1;have := T.degrees _ e.lt;omega
  obtain ⟨ns,nd,ok,len⟩ := p.enc.degree c (p.proper.occ _ ne)
  rw [len,←(p.heightEq e).2,p.ok.height,popExact p.width]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_range.filter _)).mpr
  intro j
  rw [ok,List.mem_filter,List.mem_range]
  constructor
  · intro d
    have l : j<31 := by
      rcases d with d|d
      · exact ((p.enc.rows _ _).mp d).2.1
      · exact ((p.enc.rows _ _).mp d).1
    exact ⟨by omega,(p.readNbr e.lt e.point l).mpr d⟩
  · rintro ⟨hj,h⟩
    exact (p.readNbr e.lt e.point (lowOfSet (p.ok.nbrSmall _) p.width hj h)).mp h

theorem allEdges (e : Entry a k i c) (hj : j<31) :
    bit a.nv i j=true ↔ T.adj c j := by
  rw [Job.nv,p.readNbr e.lt e.point hj]
  refine ⟨p.proper.real.adj,?_⟩
  intro h
  apply Classical.byContradiction
  intro no
  have ne : v.lab c≠0 := by have := (p.heightEq e).1;have := T.degrees _ e.lt;omega
  have m := p.proper.real.missing1 (p.proper.occ _ ne) h no
  have := p.drawnEq e
  omega
end Reads
end
end T31.Search.Packed.Star
