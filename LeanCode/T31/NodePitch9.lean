module
public import T31.NodeCurve9
public import T31.JetAudit
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def ticks (d : Data) (k : ℕ) := geometry d (k+1) - geometry d k
def raw (d : Data) (k N j : ℕ) := geometry d k + ticks d k * j / N
def pitch (d : Data) (k l : ℕ) : ℝ := ((ticks d k:ℝ)+512) / scale / 2^l

theorem floor_delta {w n j : ℕ} (p : 0<n) (big : n ≤ w) :
    (w*j/n < w*(j+1)/n) ∧ n*(w*(j+1)/n) ≤ n*(w*j/n)+w+n := by
  have a := Nat.mod_add_div (w*j) n
  have b := Nat.mod_add_div (w*(j+1)) n
  have u := Nat.mod_lt (w*j) p
  have v := Nat.mod_lt (w*(j+1)) p
  have t := b.trans (show w*(j+1) = w*j+w by ring)
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=n)
    omega
  omega

variable {d : Data} {k l j : ℕ}

theorem left_at (w : k < d.k-1) : geometry d k = at40 d.kn k := by
  have t : Nat.beq k (d.k-1) = false := Bool.eq_false_iff.mpr (fun z => w.ne (Nat.eq_of_beq_eq_true z))
  unfold geometry
  rw [show Nat.sub d.k 1 = d.k-1 from rfl,t]
  rfl

theorem pos_at (w : geometry d k ≤ geometry d (k+1)) (h : j ≤ 2^l) :
    pos d l (k*2^l+j) = (raw d k (2^l) j:ℝ)/scale := by
  have p : 0 < (2:ℕ)^l := by positivity
  rcases h.eq_or_lt with rfl|e
  · rw [show k*2^l+2^l=(k+1)*2^l by ring]
    simp [pos, raw,ticks,Nat.mul_div_cancel _ p,Nat.add_sub_of_le w]
  have x : (k*2^l+j)/2^l = k := by
    rw [add_comm,Nat.add_mul_div_right _ _ p,Nat.div_eq_of_lt e,zero_add]
  simp only [pos,x,Nat.mul_add_mod_of_lt e]
  rfl

structure SpanOK (d : Data) (k l : ℕ) : Prop where
  start : k < d.k-1
  lo : 51900000000 ≤ geometry d k
  hi : geometry d (k+1) ≤ 106230000000
  size : 2^l ≤ ticks d k
  deep : l ≤ 9

theorem span_cell {I i : ℕ} (h : SpanOK d k l) (v : j < 2^l) (e : 8*I+i=k*2^l+j) :
    Slab d k (axis d l I i) ∧
    (axis d l I i).hi-(axis d l I i).lo ≤ pitch d k l := by
  have p : 0 < (2:ℕ)^l := by positivity
  have le : geometry d k ≤ geometry d (k+1) := by
    have := h.size
    unfold ticks at this
    omega
  have a : geometry d k ≤ raw d k (2^l) j := Nat.le_add_right _ _
  have b : raw d k (2^l) (j+1) ≤ geometry d (k+1) := by
    have u := Nat.div_le_div_right (c:=2^l) (Nat.mul_le_mul_left (ticks d k) (show j+1≤2^l by omega))
    rw [Nat.mul_div_cancel _ p] at u
    unfold ticks at u
    unfold raw ticks
    omega
  have t := floor_delta p h.size (j:=j)
  have lt : raw d k (2^l) j < raw d k (2^l) (j+1) := Nat.add_lt_add_left t.1 _
  have s : (2:ℕ)^l ≤ 512 := (Nat.pow_le_pow_right (by decide : 0<2) h.deep).trans (by decide)
  have w : 2^l * raw d k (2^l) (j+1) ≤ 2^l * raw d k (2^l) j + ticks d k + 512 := by
    unfold raw
    rw [Nat.mul_add (2^l) (geometry d k),Nat.mul_add (2^l) (geometry d k)]
    have tt := t.2
    omega
  unfold axis
  rw [e,Nat.add_assoc (k*2^l),pos_at le v.le,pos_at le (show j+1≤2^l by omega)]
  constructor
  · constructor
    · refine ⟨?_,(div_lt_div_of_pos_right (Nat.cast_lt.mpr lt) scale_pos),?_⟩
      · apply le_trans _ (to_meas (h.lo.trans a))
        norm_num [measuredP,scale]
      apply le_trans (to_meas (b.trans h.hi))
      norm_num [measuredP,scale]
    · exact h.start
    · unfold knot
      rw [← left_at h.start]
      exact to_meas a
    exact to_meas b
  change (raw d k (2^l) (j+1):ℝ)/scale - _ ≤ _
  rw [← sub_div,pitch,le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_le_div_iff_of_pos_right scale_pos]
  have w' := Nat.cast_le (α:=ℝ) |>.mpr w
  push_cast at w'
  linarith only [w']

theorem caps9 {dr : ℕ} {a rows : ℕ → ℕ} {t : Tables} {X : Segment} {r : ℝ}
    (sn : Sensor d t a) (kn : knots d = true) (top : topology d = true)
    (aud : every (B4.audit d t rows) 87 = true) (b : dr < 174) (u : Slab d k X) (x : X.inside r) :
    Caps d dr k (atN (rows dr) 768 k) r := by
  have e : dr/2 < 87 := by omega
  have p := sn.tab_both (spanK kn u.index) (s:=r) ⟨u.low.trans x.1,x.2.trans u.high⟩ top e
    (forall_ok aud _ e)
  rcases show dr=2*(dr/2) ∨ dr=2*(dr/2)+1 by omega with h|h
  · rw [h];exact p.1
  rw [h];exact p.2.1

end
end T31.Node
