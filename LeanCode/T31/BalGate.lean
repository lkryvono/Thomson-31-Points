module
public import T31.BuyGate
public import T31.SlotClear
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane Toll G16.Speed
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
variable {r : Roll} {n y z x page slot : Nat} {t : Till} {a : Ledger}
theorem Positioned.active (w : Positioned r n y z x page slot)
    (h : Scope (markedPages r) 0 r.frames) :
    hot r (z*n+y) = true := by
  have v := h _ (Nat.zero_le _) w.bound
  simp only [markedPages,Bool.and_eq_true,Nat.beq_eq] at v
  obtain ⟨_,u⟩ := v
  change (r.b (r.a ((r.b page).base/6))).base=(r.b page).base at u
  have d := w.base
  have e : (r.b page).base/6=(z*n+y)/6 := by omega
  rw [e] at u
  exact Nat.beq_eq.mpr (show (r.b (r.a ((z*n+y)/6))).base+(z*n+y)%6=z*n+y by rw [u,d])

theorem lane {f : Nat → Bool} {n : Nat} (h : Lanes.every f n=true) (i : Nat) (u : i<n) :
    f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Lanes.every,Bool.and_eq_true] at h
    by_cases b : i<n
    · exact ih h.1 b
    · rw [show i=n by omega];exact h.2

structure Charged (r : Roll) (t : Till) (a : Ledger) (pair z y page slot u : Nat) : Prop where
  room : pair<t.K*t.K
  index : u<(a pair).size
  dim : (a pair).rate.d=t.c
  stop : (a pair).rate.length=t.count
  cost : ((a pair).debit u).X = (r.b page).bill >>> (96*(5-slot/162))
  fst : ∀ p, p<t.c → ((a pair).debit u).P p=t.left z p
  snd : ∀ p, p<t.c → ((a pair).debit u).Q p=t.right y p

theorem charge (w : Positioned r t.n y z x page slot)
    (h : Scope (markedPages r) 0 r.frames)
    (v : Scope (billTest t r a) 0 (t.K*t.K)) {i j : Nat}
    (hi : i<t.K) (hj : j<t.K) (fi : t.Contains i z) (fj : t.Contains j y) :
    ∃ u, Charged r t a (i*t.K+j) z y page slot u := by
  have room : i*t.K+j<t.K*t.K := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right t.K hi)
    rw [Nat.succ_mul];omega
  have div : (i*t.K+j)/t.K=i := by
    rw [Nat.mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hj,Nat.add_zero]
  have mod : (i*t.K+j)%t.K=j := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  have g := v _ (Nat.zero_le _) room
  simp only [billTest,Bool.and_eq_true,Nat.beq_eq] at g
  change _ ∧ Lanes.every (fun b => Lanes.every (fun c =>
    pay t r (a (i*t.K+j)) (t.lo ((i*t.K+j)/t.K)+b) (t.lo ((i*t.K+j)%t.K)+c)
      (b*t.span ((i*t.K+j)%t.K)+c)) (t.span ((i*t.K+j)%t.K))) (t.span ((i*t.K+j)/t.K)) = true at g
  rw [div,mod] at g
  obtain ⟨l,hl,rfl⟩ := fi
  obtain ⟨m,hm,rfl⟩ := fj
  have b := lane (lane g.2 l hl) m hm
  have z1 : hot r (Nat.add (Nat.mul (t.lo i+l) t.n) (t.lo j+m)) = true := w.active h
  simp only [pay,z1,cond_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at b
  refine ⟨l*t.span j+m,room,b.1.1,g.1.1,g.1.2,?_,?_,?_⟩
  · rw [w.bill,w.pos];exact b.1.2
  · exact fun p hp => Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (lane b.2 p hp)).1
  · exact fun p hp => Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (lane b.2 p hp)).2
end G16.Zone
end
