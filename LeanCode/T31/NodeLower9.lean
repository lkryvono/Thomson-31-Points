module
public import T31.Payment8
public import T31.LanePhysical
public import T31.PriceId4
public import T31.NodeAnalysis9
@[expose] public section
namespace T31.Node
open T31.One Lane CaseGeometry Cert Finset T31.Assembly.Production
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def InEdge (d : Data) (i j : ℕ) (x : ℝ) :=
  let n := dir d i j / 2
  (lo d n:ℝ)/scale ≤ x ∧ x ≤ (hi d n:ℝ)/scale

def FaceBound (d : Data) (i : ℕ) (t : ℤ) : Prop :=
  ∀ x y z, InEdge d i 0 x → InEdge d i 1 y → InEdge d i 2 z →
  Face.P16.Domain x y z → (t : ℝ)/scale ≤ billP d i x y z

def RadialOK (d : Data) : Prop :=
  ∀ {Y : Config} {A : Faceted Y}, Ready31 A → HasCode A d → PairTest A → Radial A d

theorem standard {d : Data} (ht : topology d = true) (h : outer d = true) : RadialOK d :=
  fun hg code pt => radial hg code.graph pt ht shared h

-- The old bill_price and xyz_domain take an index pack only to extract its Data.
def idx (d : Data) : B4.Pack :=
  ⟨⟨d,⟨0,0,0,0,0,0,0,0,0,0⟩,[]⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩,0,0,0,0,0,0,0,0⟩,0,[]⟩

theorem balance {d : Data} (ok : total d = true) (m : Checked d) :
    cap + (harmonicData d m).trace + debit d + ∑ i, angRate d i * (2*Real.pi) ≤
      (d.free:ℝ)/scale + d.debt/scale := by
  obtain ⟨_,_,ht,pay⟩ := read_total ok
  have pay' := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr pay) scale_pos.le
  push_cast at pay'
  rw [trace_eq,show cap = 38553083806400/scale by unfold scale cap; norm_num]
  simp only [add_div] at pay'
  have b := ball_paid ht
  have a := angle_paid d
  simp only [add_div] at b ⊢
  linarith only [pay',b,a]

variable {Y : Config} {A : Faceted Y} {d : Data}

theorem nonedge (hg : Ready31 A) (code : HasCode A d) (ht : topology d = true)
    (tot : total d = true) (r : Radial A d) (s : Span Y d) (b : FrameBook Y d) :
    (d.free:ℝ)/scale + ∑ n ∈ Active d, (((rates s b).tr n).left Y + ((rates s b).tr n).right Y)
      ≤ ∑ n ∈ Face.nonedges A, residual d Y n.1 n.2 := by
  have rem := code.agree.leftover ht code.graph
  have inj := assigned_inj (S:=Active d) (q:=dst d) (role:=fun n => role d (pid n.1 n.2))
    (index:=id) Function.injective_id code.agree.used
  apply le_trans (add_le_add_left (code.agree.paid ht code.graph tot).le _)
  apply assign code.target inj (ψ:=fun n => residual d Y n.1 n.2)
    (a:=fun e => ((rates s b).tr e).left Y) (b:=fun e => ((rates s b).tr e).right Y)
  · intro n hn
    apply r.free n (mem_sdiff.mp hn).1
    rw [rem] at hn
    exact (mem_filter.mp hn).2
  intro e he
  obtain ⟨hp,hm,hc⟩ := transferSupport code r s b he
  exact opposite_pair _ _ hg.geo.admiss _ _ _ hp hm hc

theorem face_sum (hg : Ready31 A) (code : HasCode A d) (ht : topology d = true)
    (hk : knots d = true) (box : Box Y d) (s : Span Y d) (b : FrameBook Y d)
    {t : ℕ → ℤ} (debt : (d.debt : ℤ) < ∑ i ∈ range 58, t i)
    (faces : ∀ i, i<58 → FaceBound d i (t i)) :
    (d.debt:ℝ)/scale < ∑ i ∈ range 58, (rates s b).cost d Y i := by
  have h : (d.debt:ℝ) < ∑ i ∈ range 58, (t i:ℝ) := by exact_mod_cast debt
  apply lt_of_lt_of_le (div_lt_div_of_pos_right h scale_pos)
  rw [sum_div]
  refine sum_le_sum ?_
  intro i hi
  have u := mem_range.mp hi
  have g (k : ℕ) (hk' : k<3) : InEdge d i k (xyz (idx d) Y i k) :=
    side_box ht box (dir_lt ht u hk')
  have p := faces i u _ _ _ (g 0 (by decide)) (g 1 (by decide)) (g 2 (by decide))
    (xyz_domain (q:=idx d) hg code ht u)
  apply le_trans (p.trans (bill_price (q:=idx d) hg code ht hk s u).le)
  exact le_of_eq (Finset.sum_congr rfl fun j _ => (side_core ht b s (dir_lt ht u j.isLt)).symm)

theorem lower9 {d : Data} (ht : topology d = true) (tot : total d = true) (m : Checked d)
    (rad : RadialOK d) (hk : knots d = true) {t : ℕ → ℤ}
    (debt : (d.debt:ℤ) < ∑ i ∈ range 58, t i)
    (faces : ∀ i, i<58 → FaceBound d i (t i)) : Lower8 d := by
  intro Y A hg code pt box
  obtain ⟨s⟩ := span_exists hg code ht hk
  obtain ⟨b⟩ := frame_book hg code
  let v := rates s b
  have f := face_sum hg code ht hk box s b debt faces
  have n := nonedge hg code ht tot (rad hg code pt) s b
  have bal := balance tot m
  have shift : pairs (residual d Y) - (harmonicData d m).trace - debit d ≤ energy Y - ball d Y := by
    apply effective hg.geo.admiss
    intro i j ij
    have r := roundPair (hg.geo.admiss.2 i) (hg.geo.admiss.2 j)
      (residual_eq d Y m ij) (c1_err _ _ _) (c2_err _)
    rw [show 4*(1/scale) = 4/scale by ring] at r
    linarith only [r]
  have angleEq : ∀ i, spherical A i = 2*Real.pi :=
    A.angle_sum hg.geo.admiss (by norm_num : (0:ℝ)≤0.845) hg.geo.cap hg.geo.facial
  have flags : Flags A v.k v.l := code.corners hg ht
  have tilts : 0 ≤ ∑ e ∈ A.edges, tilt Y v.k v.l (fun e => v.W (sid d e)) e := by
    refine sum_nonneg fun e he => ?_
    obtain ⟨ne,p,q⟩ := flags e he
    apply mul_nonneg _ (turn_sign hg.geo.admiss hg.geo.cap A ne p q).1
    rw [← edges_eq ht code.graph hg] at he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    change 0 ≤ v.W (sid d (ends d j))
    rw [(ends_info ht (mem_range.mp hj)).2.2]
    exact div_nonneg (s.positive _ _ (mem_range.mp hj)) (by norm_num)
  let a : Cert.Face := ⟨⟨0,0,0,0,0,0⟩,⟨0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0⟩⟩
  have eq := v.sum hg code.graph ht flags (s:=List.replicate 58 a) (by simp)
  rw [bill_eq,List.length_replicate] at eq
  simp only [angleEq,zero_add] at eq
  have split : (∑ p ∈ Face.nonedges A, residual d Y p.1 p.2) +
      (∑ e ∈ A.edges, residual d Y e.1 e.2) = pairs (residual d Y) := by
    rw [← pairs_all]
    exact sum_sdiff (show A.edges ⊆ Face.Pairs from filter_subset _ _)
  dsimp only [v] at tilts eq
  unfold cap at bal
  unfold ball at shift
  linarith only [f,n,bal,shift,eq,tilts,split]
end
end T31.Node
