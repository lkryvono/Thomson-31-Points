module
public import T31.NodeUnpack10
public import T31.NodePlaced10
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {d : Data} {x : ℝ} {k l dr row wor e i : ℕ} {X : Segment}

theorem audit_opp10 {t : Tables} {rows : ℕ → ℕ} {n : ℕ}
    (aud : every (B4.audit d t rows) 87 = true) (bd : n < 87) (h : k < d.k-1) :
    OppLanes (atN (rows (2*n)) 768 k) (atN (rows (2*n+1)) 768 k) := by
  have p := forall_ok aud n bd
  have q := forall_ok (unbind (unbind (unbind (unbind p)))) k h
  exact (smooth_entry (dr:=2*n) q).opp

structure Reversed10 (row wor e : ℕ) : Prop where
  S : fs10 wor e = fs10 row e
  U : fu10 wor 2 e = fu10 row 3 e
  V : fu10 wor 3 e = fu10 row 2 e
  W : fw10 wor e = fw10 row e

theorem reversed10 (op : OppLanes row wor) (e : ℕ) : Reversed10 row wor e := by
  have h0 := two_lanes op.a (show 0<2 by decide)
  have h1 := two_lanes op.a (show 1<2 by decide)
  constructor <;> simp only [fs10,fu10,fw10,← lane_eq10,h0,h1,op.b,op.c,op.d]

def lanes10 (live rev : Bool) (v : ℕ → Node10.Base) : Words10 :=
  ⟨fun i => if rev then (v i).sm else (v i).sp,
   fun i => if live then (if rev then (v i).P else (v i).Q) else 536870912,
   fun i => if live then (if rev then (v i).Q else (v i).P) else 536870912,
   fun i => if live then (if rev then (v i).rm else (v i).rp) else 268435456,
   fun i => (v i).wu,fun i => (v i).wr⟩

structure AtBare10 (s : BasePart10) (a : Fees ℝ) (row e i : ℕ) (x : ℝ) : Prop where
  S : s.sc i + fs10 row e ≤ a.offset + 2*a.halfW - s.σ + 2
  W : 2*a.halfW ≤ s.wu i
  R : s.wr i + fw10 row e ≤ 2*a.halfW*(x^2-s.κ) + 1/16

theorem interpolateBare10 {rev : Bool} {v : ℕ → Node10.Base} {σ κ : ℝ}
    (h : l ≤ 9) (un : linked d (dr/2) = false)
    (sl : Slab d k X) (size : X.hi-X.lo ≤ pitch d k l)
    (curve : SideCurved10 X d dr row σ κ)
    (lo : AtBare10 ((lanes10 false rev v).part σ κ) (fees d dr X.lo) row (eWord d k l) i X.lo)
    (hi : AtBare10 ((lanes10 false rev v).part σ κ) (fees d dr X.hi) row (eWord d k l) (i+1) X.hi)
    (hx : X.inside x) :
    ((lanes10 false rev v).part σ κ).Valid (fees d dr x) i (X.frac x) x := by
  let s := (lanes10 false rev v).part σ κ
  have V := sl.valid
  have hS := scale_pos
  constructor
  · exact paid_lerp10 V hx curve.S (by unfold fs10; positivity)
      (fee_s10 h size V row) lo.S hi.S
  · simp [mean1,Words10.part,lanes10,fees,un,lerp,fp28]; norm_num; linarith
  · simp [mean1,Words10.part,lanes10,fees,un,lerp,fp28]; norm_num; linarith
  · simp [mean1,Words10.part,lanes10,fees,un,lerp,fp28]; norm_num
  · have u := paid_lerp10 (a:=-s.wu i) (b:=-s.wu (i+1)) V hx curve.W
        (le_refl 0) (by simp [Segment.fee])
        (by rw [add_zero];exact neg_le_neg lo.W) (by rw [add_zero];exact neg_le_neg hi.W)
    change _ ≤ -(2*(fees d dr x).halfW) at u
    rw [show lerp (X.frac x) (-s.wu i) (-s.wu (i+1)) = -mean1 (X.frac x) s.wu i by
      unfold mean1 lerp;ring] at u
    exact neg_le_neg_iff.mp u
  · exact paid_lerp10 V hx curve.R (by unfold fw10; positivity)
      (fee_w10 h size V row) lo.R hi.R

end
end T31.Node
