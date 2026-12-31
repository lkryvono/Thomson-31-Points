module
public import T31.GripRow
public import T31.Skip4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 32000
set_option maxHeartbeats 1500000
def inBound (a : SideBox) :=
  Nat.ble (big+51900000000) a.r.l && Nat.ble a.r.h (big+106230000000)
def cellValid (d : Data) (a b c : SideBox) (D : I) (x y z : Row) :=
  let g := gMeet a b c
  inBound a && inBound b && inBound c && Nat.blt (big+100000000) (gMin a b c) &&
    rootOK g D && goodRow d a b c g D x && goodRow d b c a g D y && goodRow d c a b g D z

def stripValid (q : B4.Pack) (p : SGrid) (j w h : ℕ) :=
  let a := atN h 24 0
  let b := atN h 24 1
  let c := atN h 24 2
  let t := q.r.t
  outside t a b c ||
   (Nat.beq (get 136 w 0) (get 136 h 0) && boxOK q.r.d t.mesh t.axes w &&
    (h.testBit 72 ||
      (Nat.beq (Slice p.a j 0) a && Nat.beq (Slice p.b j 0) b && Nat.beq (Slice p.c j 0) c &&
        cellValid q.r.d (cellAt t.mesh a) (cellAt t.mesh b) (cellAt t.mesh c)
          (fromTab (t.axes (atN (w >>> 136) 16 0)) 7) (Slice p.a j) (Slice p.b j) (Slice p.c j))))
def readStrip (q : B4.Pack) (f : Cert.Face) (x : B4.Extra) (j : ℕ) :=
  bindN (q.r.t.box (atN (at40 f.cp.it j) 16 0)) fun w =>
    bindN (head4 x.hdr j) fun h => stripValid q x.g j w h
def strips (q : B4.Pack) (f : Cert.Face) (x : B4.Extra) :=
  every (readStrip q f x) f.cp.nl
variable {q : B4.Pack} {a b c j h w : ℕ} {u : SideBox} {D : I} {x y z : Row} {p : SGrid}
theorem bounded_len {r : ℝ} (l : big+51900000000≤u.r.l) (h : u.r.h≤big+106230000000) (e : Side u r) : Bounded r := by
  have t := (val_mono l).trans e.len.lo
  have s := e.len.hi.trans (val_mono h)
  rw [val_big] at t s
  constructor
  · exact le_trans (by norm_num [scale] : (0.519:ℝ) ≤ (51900000000:ℕ)/scale) t
  exact s.trans (by norm_num [scale])
theorem inBound.ok {r : ℝ} (t : inBound u = true) (e : Side u r) : Bounded r :=
  bounded_len (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp t).1)
    (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp t).2) e
theorem cellValid.ok (t : cellValid q.r.d (cellAt q.r.t.mesh a) (cellAt q.r.t.mesh b)
    (cellAt q.r.t.mesh c) D x y z = true) :
    SideGeo q x a b c ∧ SideGeo q y b c a ∧ SideGeo q z c a b := by
  simp only [cellValid,Bool.and_eq_true,Nat.blt_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨T,U⟩,V0⟩,L⟩,R⟩,X⟩,Y⟩,Z⟩ := t
  have B : ∀ r ∈ cell q a, ∀ s ∈ cell q b, ∀ v ∈ cell q c,
      FieldBox (cellAt q.r.t.mesh a) (cellAt q.r.t.mesh b) (cellAt q.r.t.mesh c)
       (gMeet (cellAt q.r.t.mesh a) (cellAt q.r.t.mesh b) (cellAt q.r.t.mesh c)) D r s v := by
    intro r pr s ps v pv
    exact meet_data (at_mesh pr) (at_mesh ps) (at_mesh pv) (inBound.ok T (at_mesh pr))
      (inBound.ok U (at_mesh ps)) (inBound.ok V0 (at_mesh pv)) L R
  refine ⟨?_,?_,?_⟩
  · intro r hr s hs v hv
    rw [← (cell_range q a).1,← (cell_range q a).2]
    exact (B r hr s hs v hv).good X
  · intro s hs v hv r hr
    rw [← (cell_range q b).1,← (cell_range q b).2]
    exact (B r hr s hs v hv).rotate.good Y
  intro v hv r hr s hs
  rw [← (cell_range q c).1,← (cell_range q c).2]
  exact (B r hr s hs v hv).rotate.rotate.good Z
theorem stripValid.ok (t : stripValid q p j w h = true)
    (e : get 72 h 0 = rect a b c) (dom : InDom q a b c) :
    Header q h ∧ VerifiedBox q p j a b c := by
  have d0 := dom
  obtain ⟨_,_,_,ax,by',cz,_⟩ := d0
  obtain ⟨A,B,C⟩ := split_key e ax.2.2.1 by'.2.2.1 cz.2.2.1
  simp only [stripValid,A,B,C,inside_not_out dom,Bool.false_or,Bool.and_eq_true,Nat.beq_eq] at t
  obtain ⟨⟨E,F⟩,u⟩ := t
  have H : Header q h := ⟨_,E,F⟩
  rw [(H.row e dom).1,Bool.false_or] at u
  simp only [Bool.and_eq_true,Nat.beq_eq] at u
  obtain ⟨⟨⟨k,l⟩,m⟩,S⟩ := u
  obtain ⟨X,Y,Z⟩ := cellValid.ok S
  exact ⟨H,k,l,m,X,Y,Z⟩

end
end T31.One.Lane.Fix
