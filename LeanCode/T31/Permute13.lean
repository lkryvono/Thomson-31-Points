module
public import T31.Contract13

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Sorted
open Face Fix Fix.G13
noncomputable section
variable {i j k : Branch} {X Y Z : Interval} {L a b c : ℝ} {x y z W H : ℕ} {p : Row}

theorem slice_swap :
    (Branch.slice i k j c b).dd a = (Branch.slice i j k b c).dd a := by
  have main : i.main c b = i.main b c := by
    unfold Branch.main
    rw [add_comm (c^2),mul_comm c b]
  have own (u v : ℝ) : Jet.own v u = Jet.own u v := by
    unfold Jet.own
    simp only [angle_swap _ u v,Δ_swap _ u v,mul_comm v u]
  unfold Branch.slice Branch.algebra Branch.angular
  rw [main,own (Jet.dot.v b) (Jet.dot.v c)]
  simp only [Jet.add]
  ring

theorem pure_swap (h : Branch.Pure i j k X Y Z L) : Branch.Pure i k j X Z Y L := by
  intro r hr v hv u hu
  obtain ⟨p,q,m,s,t,l,n⟩ := h r hr u hu v hv
  rw [Δ_swap _ (Jet.dot.v u) (Jet.dot.v v),slice_swap]
  exact ⟨p,q,m,t,s,l,n⟩
theorem local_swap (h : P13.Local i j k X Y Z L) :
    P13.Local i k j X Z Y L := by
  obtain ⟨A,B,C,r,s,t,e⟩ := h.cert
  exact ⟨A,C,B,pure_swap r,pure_swap t,pure_swap s,by linarith only [e]⟩
theorem local_rot (h : P13.Local i j k X Y Z L) :
    P13.Local j k i Y Z X L := by
  obtain ⟨A,B,C,r,s,t,e⟩ := h.cert
  exact ⟨B,C,A,s,t,r,by linarith only [e]⟩

def proved (x y z W : ℕ) (p : Row) : Prop :=
  ∀ {i j k : Branch} {X Y Z : Interval} {a b c : ℝ},
    Track x i X a → Track y j Y b → Track z k Z c → Shift i j k W →
      ∃ L, P13.Local i j k X Y Z L ∧ p.Correct i j k a b c L

theorem direct (h : verify x y z W H p = true) : proved x y z W p :=
  fun l m n s => verify_sound l m n s h
theorem rotate (h : proved x y z W p) :
    proved y z x W ⟨p.f,p.y,p.z,p.x⟩ := by
  intro j k i Y Z X b c a m n l s
  obtain ⟨L,u,v⟩ := h l m n s.rot.rot
  obtain ⟨t,A,B,D⟩ := v
  exact ⟨L,local_rot u,by dsimp only;linarith only [t],B,D,A⟩

theorem raw_swap (i : Branch) (a b c : ℝ) : i.raw a c b = i.raw a b c := by
  unfold Branch.raw
  rw [add_comm (c^2),mul_comm c b,sub_right_comm]
theorem reverse (h : proved x y z W p) :
    proved x z y W ⟨p.f,p.x,p.z,p.y⟩ := by
  intro i k j X Z Y a c b l n m s
  obtain ⟨mid,d,t,u,v,w,p0,p1,p2,cap,z0,z1,z2⟩ := s
  obtain ⟨L,A,B⟩ := h l m n ⟨mid,d,t,u,w,v,p0,p2,p1,by linarith only [cap],z0,z2,z1⟩
  obtain ⟨r,P,Q,R⟩ := B
  refine ⟨L,local_swap A,?_,?_,?_,?_⟩
  · rw [raw_swap i a b c,raw_swap k c a b,raw_swap j b c a,add_right_comm (i.raw a b c)]
    exact r
  · rw [angle_swap]; exact P
  · rw [angle_swap]; exact R
  · rw [angle_swap]; exact Q
end
end T31.Sorted

-- The local theorem audit includes private lemmas.
