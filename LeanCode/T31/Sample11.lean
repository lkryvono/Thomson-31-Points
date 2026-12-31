module
public import T31.Scalar11
public import T31.Rec10
@[expose] public section
noncomputable section
namespace T31.Node.Red
open T31.One Lane Lane.Fix Cert T31.Face Est Record Node10
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 620

def tick (d : Data) (l I i : ℕ) :=
  let n := 8*I+i
  let k := n/2^l
  let a := geometry d k
  a + (geometry d (k+1)-a)*(n%2^l)/2^l
def white (w : ℕ) := included9 w (rep 576 9 * (2^80-1))
theorem white_ok {w : ℕ} (h : white w = true) : Strided10 w (Lane.get 576 w) 80 := by
  obtain ⟨p,q⟩ := width10 (by decide : 80 ≤ 576) (by decide : 0<576)
    (rfl : rep 576 9 * (2^80-1) = _) h
  exact ⟨(pack_get p).symm,q⟩
def uni (u : Uni) (i : ℕ) : Uni := ⟨Lane.get 576 u.on i,
    Lane.get 576 u.a0 i,
    Lane.get 576 u.a1 i,
    Lane.get 576 u.b0 i,
    Lane.get 576 u.b1 i,
    Lane.get 576 u.b2 i,
    Lane.get 576 u.c0 i,
    Lane.get 576 u.c1 i,
    Lane.get 576 u.c2 i,
    Lane.get 576 u.c3 i,
    Lane.get 576 u.q0 i,
    Lane.get 576 u.q1 i,
    Lane.get 576 u.Q0 i,
    Lane.get 576 u.Q1 i,
    Lane.get 576 u.Q2 i,
    Lane.get 576 u.r0 i,
    Lane.get 576 u.r1 i,
    Lane.get 576 u.R0 i,
    Lane.get 576 u.R1 i,
    Lane.get 576 u.R2 i,
    Lane.get 576 u.s0 i,
    Lane.get 576 u.s1 i,
    Lane.get 576 u.S0 i,
    Lane.get 576 u.S1 i,
    Lane.get 576 u.S2 i,
    Lane.get 576 u.hr i,
    Lane.get 576 u.p1 i,
    Lane.get 576 u.p2 i,
    Lane.get 576 u.p3 i,
    Lane.get 576 u.p4 i,
    Lane.get 576 u.p5 i,
    Lane.get 576 u.p6 i,
    Lane.get 576 u.p7 i,
    Lane.get 576 u.v0 i,
    Lane.get 576 u.v1 i⟩
def uniOK (u : Uni) := white u.on &&
    white u.a0 &&
    white u.a1 &&
    white u.b0 &&
    white u.b1 &&
    white u.b2 &&
    white u.c0 &&
    white u.c1 &&
    white u.c2 &&
    white u.c3 &&
    white u.q0 &&
    white u.q1 &&
    white u.Q0 &&
    white u.Q1 &&
    white u.Q2 &&
    white u.r0 &&
    white u.r1 &&
    white u.R0 &&
    white u.R1 &&
    white u.R2 &&
    white u.s0 &&
    white u.s1 &&
    white u.S0 &&
    white u.S1 &&
    white u.S2 &&
    white u.hr &&
    white u.p1 &&
    white u.p2 &&
    white u.p3 &&
    white u.p4 &&
    white u.p5 &&
    white u.p6 &&
    white u.p7 &&
    white u.v0 &&
    white u.v1
theorem uni_ok {u : Uni} (h : uniOK u = true) : UniCode u (uni u) := by
  simp only [uniOK,Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv,ha0⟩,ha1⟩,hb0⟩,hb1⟩,hb2⟩,hc0⟩,hc1⟩,hc2⟩,hc3⟩,hq0⟩,hq1⟩,hQ0⟩,hQ1⟩,hQ2⟩,hr0⟩,hr1⟩,hR0⟩,hR1⟩,hR2⟩,hs0⟩,hs1⟩,hS0⟩,hS1⟩,hS2⟩,hhr⟩,hp1⟩,hp2⟩,hp3⟩,hp4⟩,hp5⟩,hp6⟩,hp7⟩,hv0⟩,hv1⟩
  exact ⟨white_ok hv,
    white_ok ha0,
    white_ok ha1,
    white_ok hb0,
    white_ok hb1,
    white_ok hb2,
    white_ok hc0,
    white_ok hc1,
    white_ok hc2,
    white_ok hc3,
    white_ok hq0,
    white_ok hq1,
    white_ok hQ0,
    white_ok hQ1,
    white_ok hQ2,
    white_ok hr0,
    white_ok hr1,
    white_ok hR0,
    white_ok hR1,
    white_ok hR2,
    white_ok hs0,
    white_ok hs1,
    white_ok hS0,
    white_ok hS1,
    white_ok hS2,
    white_ok hhr,
    white_ok hp1,
    white_ok hp2,
    white_ok hp3,
    white_ok hp4,
    white_ok hp5,
    white_ok hp6,
    white_ok hp7,
    white_ok hv0,
    white_ok hv1⟩
def yy (u : Uni) (Y i j : ℕ) :=
  match j with
  | 0 => Lane.get 576 u.p1 i
  | 1 => Lane.get 576 u.p2 i
  | 2 => Lane.get 576 u.p3 i
  | 3 => Lane.get 576 u.p4 i
  | 4 => Lane.get 576 u.p5 i
  | 5 => Lane.get 576 u.p6 i
  | 6 => Lane.get 576 u.p7 i
  | j+7 => Lane.get 576 (word17 Y j) i
def ys (u : Uni) (Y i : ℕ) (j : Fin 24) := yy u Y i j.val
theorem tail_ok {Y : ℕ} (u : Uni) (h : every (fun j => white (word17 Y j)) 17 = true) (j : Fin 17) :
    Strided10 (word17 Y j) (fun b => ys u Y b (index17 j)) 80 := by
  simp only [ys,index17,Nat.add_comm 7 j.val,yy]
  exact white_ok (each h j.val j.isLt)
def wt (d : Data) (k l I i : ℕ) : ℝ :=
  ((tick d l I i - at40 d.kn k : ℕ):ℝ) / ((at40 d.kn (k+1) - at40 d.kn k : ℕ):ℝ)
def sample (d : Data) (l I Y : ℕ) (p : Piece10) (i : ℕ) :=
  let r := tick d l I i
  let a := at40 d.kn p.k
  let b := at40 d.kn (p.k+1)
  let u := uni p.u i
  p.hh.testBit (576*i+575) && Nat.blt 0 r && Nat.blt r (2*D) &&
  Nat.blt a b && Nat.ble a r && Nat.ble r b &&
  checkTerms u r (tick d l I 0) (b-r) (r-a) (b-a) &&
  near u.hr (q*D) (2*r) && every (fun j => Cert.Z.compute D r (j+1) (testP (yy p.u Y i j))) 24

theorem sample_ok {d : Data} {l I Y i : ℕ} {p : Piece10}
    (bp : p.k+1 < d.k) (ok : sample d l I Y p i = true) :
    (p.hh.testBit (576*i+575) = true ∧ Samples10 d p.k (uni p.u i) (ys p.u Y i)
       (origin d l I) (at9 d l I i) (wt d p.k l I i)) ∧
    Detail (uni p.u i) (1-wt d p.k l I i) (wt d p.k l I i) (at9 d l I i) := by
  simp only [sample,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨on,po⟩,bd⟩,ab⟩,ar⟩,rb⟩,te⟩,hr⟩,pol⟩ := ok
  let a := at40 d.kn p.k
  let b := at40 d.kn (p.k+1)
  let r := tick d l I i
  let t := wt d p.k l I i
  have P : 0 < ((b-a:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ab
  have B : Frac (r-a) (b-a) t := ⟨P,div_mul_cancel₀ _ P.ne'⟩
  have A : Frac (b-r) (b-a) (1-t) := by
    refine ⟨P,?_⟩
    rw [sub_mul,one_mul,B.eq,Nat.cast_sub ar,Nat.cast_sub rb,Nat.cast_sub ab.le]
    ring
  have pc : Piece d (at9 d l I i) p.k t := by
    refine ⟨bp,⟨?_,?_⟩,?_⟩
    · exact div_nonneg (Nat.cast_nonneg _) P.le
    · apply (div_le_iff₀ P).mpr
      rw [one_mul]; exact Nat.cast_le.mpr (Nat.sub_le_sub_right rb _)
    · change (r:ℝ)/scale = (1-t)*((a:ℝ)/scale)+t*((b:ℝ)/scale)
      have e := B.eq
      rw [Nat.cast_sub ar,Nat.cast_sub ab.le] at e
      rw [←mul_div_assoc,←mul_div_assoc,←add_div]
      congr 1
      linarith
  have w := point po bd
  obtain ⟨ax,det⟩ := terms_ok w A B te
  refine ⟨⟨on,pc,ax,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,fun j => poly_ok (i:=j) bd.le
    (each pol j.val j.isLt),?_⟩,det⟩
  have z : 0 < (r:ℝ) := by exact_mod_cast po
  change Err _ (Q*((r/scale:ℝ)⁻¹/2)) _
  apply near_ok hr
  · positivity
  push_cast
  rw [q_cast,d_cast]
  field_simp
  unfold r;ring
end T31.Node.Red
end
