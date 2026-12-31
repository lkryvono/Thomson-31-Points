module
public import T31.NodeRow10
public import T31.NodeJoint10
@[expose] public section
namespace T31.Node.Record
open T31.One Lane Lane.Form Cert Node10 T31.Face Est Lane.Fix
noncomputable section
set_option maxHeartbeats 180000
set_option maxRecDepth 8192

variable {d : Data} {r n k l I i j s t f a A C D E : ℕ}
    {x σ κ p : ℝ} {live rev odd long : Bool} {F : Fees ℝ}

def way (rev odd : Bool) : Way :=
  ⟨if rev then 1 else 0,if rev != odd then 2 else 3,
   if rev != odd then 3 else 2,if rev then 5 else 4⟩

def Bare (r : ℕ) :=
  ∀ i, i<9 → val r 2 i = 536870912 ∧ val r 3 i = 536870912 ∧
    val r 4 i = 268435456 ∧ val r 5 i = 268435456

private theorem same10 {u v : ℕ → ℕ} (a : u i = v i) (b : u (i+1) = v (i+1)) :
    mean1 p (fp28 ∘ u) i = mean1 p (fp28 ∘ v) i := by
  simp only [mean1,Function.comp_apply,a,b]

private theorem bare10 {U V Z : ℕ → ℕ}
    (hu : U i = 536870912) (hu' : U (i+1) = 536870912)
    (hv : V i = 536870912) (hv' : V (i+1) = 536870912)
    (hz : Z i = 268435456) (hz' : Z (i+1) = 268435456)
    (h : ((Words10.mk (val r j) (fun _ => 536870912) (fun _ => 536870912)
      (fun _ => 268435456) (val r 6) (val r 7)).part σ κ).Valid F i p x) :
    ((Words10.mk (val r j) U V Z (val r 6) (val r 7)).part σ κ).Valid F i p x := by
  refine ⟨h.S,?_,?_,?_,h.W,h.R⟩
  · exact (same10 (v:=fun _ => 536870912) hu hu').le.trans h.U
  · exact (same10 (v:=fun _ => 536870912) hv hv').le.trans h.V
  · exact (same10 (v:=fun _ => 268435456) hz hz').le.trans h.Z

private theorem turnAux {b : Words10}
    (h : (b.part σ κ).Valid F i p x) :
    ((Words10.mk b.sc b.V b.U b.Z b.wu b.wr).part σ κ).Valid (reverse10 F) i p x :=
  ⟨h.S,h.V,h.U,h.Z,h.W,h.R⟩

theorem orient (h : ((lanes10 live rev (scalar r)).part σ κ).Valid F i p x)
    (bare : live=false → Bare r) (hi : i<8) (odd : Bool) :
    ((rawWords r (way rev odd)).part σ κ).Valid
      (if odd then reverse10 F else F) i p x := by
  have m (o v : Bool) : way v o =
      if v then (if o then ⟨1,3,2,5⟩ else ⟨1,2,3,5⟩)
      else (if o then ⟨0,2,3,4⟩ else ⟨0,3,2,4⟩) := by cases v <;> cases o <;> rfl
  cases live
  · have l := bare rfl i (by omega)
    have u := bare rfl (i+1) (by omega)
    cases rev <;> cases odd <;>
      simp only [lanes10,scalar,rawWords,m,Bool.false_eq_true,if_false,if_true] at h ⊢
    · exact bare10 l.2.1 u.2.1 l.1 u.1 l.2.2.1 u.2.2.1 h
    · exact bare10 l.1 u.1 l.2.1 u.2.1 l.2.2.1 u.2.2.1 (turnAux h)
    · exact bare10 l.1 u.1 l.2.1 u.2.1 l.2.2.2 u.2.2.2 h
    · exact bare10 l.2.1 u.2.1 l.1 u.1 l.2.2.2 u.2.2.2 (turnAux h)
  · cases rev <;> cases odd <;>
      simp only [lanes10,scalar,rawWords,m,Bool.false_eq_true,if_false,if_true] at h ⊢
    · exact h
    · exact turnAux h
    · exact h
    · exact turnAux h

structure PaidRecord (d : Data) (n s t l I r : ℕ) : Prop where
  bare : linked d n = false → Bare r
  cells : ∀ i, i<8 → 8*I+i < 22*2^l → (axis d l I i).Valid ∧ CellPaid d n s t l I r i

theorem PaidRecord.order (z : PaidRecord d n s t l I r) (hi : i<8)
    (bd : 8*I+i<22*2^l) : at9 d l I 0 ≤ (axis d l I i).lo := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have u := z.cells i (by omega) (by omega)
    refine ((ih (by omega) (by omega)).trans u.1.2.1.le).trans_eq ?_
    simp only [axis,Nat.add_assoc]

theorem axisSpec {g : ℕ → Node10.Side} (dec : Decodes r (way rev odd) (g r) A C D E)
    (z : PaidRecord d n s t l I r) (edge : dir d f a = dirNo n rev)
    (un : long = false → linked d n = false) :
    AxisSpec10 d f a odd long (centre (slot s t rev)) A C D E g l I r := by
  refine ⟨_,dec.digits,dec.caps,?_⟩
  intro i hi bd v x hx
  have b := orient ((z.cells i hi bd).2 rev x hx) z.bare hi odd
  have p := pos_mem v.2.1 hx
  have q : 0 ≤ at9 d l I 0 := by
    have := (z.cells 0 (by decide) (by omega)).1.1
    change 519/1000 ≤ at9 d l I 0 at this
    linarith
  have tk : κ10 d l I ≤ x^2 :=
    pow_le_pow_left₀ q ((z.order hi bd).trans hx.1) 2
  have w : 0 ≤ 2*(fee10 d f a odd x).halfW := by
    cases odd <;> exact w_nonneg10 d (dir d f a) x
  have u : ((rawWords r (way rev odd)).part (centre (slot s t rev)) (κ10 d l I)).Valid
      (fee10 d f a odd x) i ((axis d l I i).frac x) x := by
    unfold fee10
    rw [edge]
    exact b
  cases long
  · have t0 : dir d f a / 2 = n := by rw [edge];cases rev <;> simp [dirNo] <;> omega
    apply dec.readA u hi p w tk <;>
      cases odd <;> simp [fee10,reverse10,fees,t0,un rfl]
  exact dec.read u hi p w tk
end
end T31.Node.Record
