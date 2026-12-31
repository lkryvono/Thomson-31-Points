module
public import T31.R6.RadFee

@[expose] public section

namespace T31.Rims
open Wide CAP Vec
set_option maxHeartbeats 1500000
structure Spec where
  a : ℕ
  b : ℕ
  c : ℕ
  x : ℕ
  y : ℕ
  w : ℕ
  l : ℕ
  m : ℕ
  n : ℕ

namespace Spec
def face (s : Spec) : Face3 := ⟨s.a,s.b,s.c⟩
def next (s : Spec) : Spec := ⟨s.b,s.c,s.a,s.y,s.w,s.x,s.m,s.n,s.l⟩
def Valid (s : Spec) (p : Rates) :=
  s.face.small ∧ s.x < 5 ∧ s.y < 5 ∧ s.w < 5 ∧
  p.possible s.face s.x ∧ p.possible s.next.face s.y ∧ p.possible s.next.next.face s.w ∧
  s.l ∈ p.book.labels s.a ∧ s.m ∈ p.book.labels s.b ∧ s.n ∈ p.book.labels s.c
theorem Valid.rot {p : Rates} {s : Spec} (h : s.Valid p) : s.next.Valid p := by
  obtain ⟨q,a,b,c,x,y,w,l,m,n⟩ := h
  exact ⟨q.rot,b,c,a,y,w,x,m,n,l⟩
theorem valid {p : Rates} {s : Spec} (h : Legal p.book.cap s.a s.b s.c s.x s.y s.w)
    (l : s.l ∈ p.book.labels s.a) (m : s.m ∈ p.book.labels s.b) (n : s.n ∈ p.book.labels s.c) :
    s.Valid p := by
  obtain ⟨⟨a,b,c,x,y,w⟩,_,_,rare⟩ := h
  refine ⟨⟨a,b,c⟩,x,y,w,?_,?_,?_,l,m,n⟩
  all_goals simp only [Rates.possible,next,face];omega

variable (s : Spec) (p : Rates)
def portion := p.book.plane.C s.l s.b s.c + p.book.Q s.l + p.price s.face s.x
def fee := s.portion p + s.next.portion p + s.next.next.portion p - p.book.fee
def transfer (R : ℕ) := Rates.pay R s.a s.x
def tick (r R : ℕ) := S*(s.portion p - s.transfer R) - (r:ℤ)*p.book.W s.l
end Spec

namespace Rates
variable (p : Rates)
def panel (d r R : ℕ) := Vec.corner (Fan.rates p.book d) r (p.line R d)
def target (F : ℤ) (L : ℕ) := 6*(A:ℤ) + S*(F+p.book.fee-L)
def pixels (F : ℤ) (L a b c R T V : ℕ) :=
  ((Nat.ble a angleBound && Nat.ble b angleBound) && Nat.ble c angleBound) &&
  decide (0 ≤ p.target F L) &&
  Vec.ok (p.panel 0 a R) (p.panel 1 b T) (p.panel 2 c V) (p.target F L).toNat

variable {p} {s : Spec} {r : ℕ}
theorem corner_lb (h : Fan.Labels p.book) (z : s.Valid p) {d j : ℕ} (hj : j<n)
    (hf : (Face3.read j).pick d = s.face) (hr : r≤angleBound) (R : ℕ) :
    Fits (p.panel d r R) (U+U) ∧ 2*(A:ℤ) + s.tick p r R ≤ atL (p.panel d r R) j := by
  obtain ⟨_,hx,_,_,m,_,_,hl,_⟩ := z
  obtain ⟨l,mem,x,w⟩ := Fan.angular h hj hf (l:=s.l) hl
  have t := Vec.corner_ok (Fan.good h d) hr (p.line_ok R d).1
  have v := t.2 l mem j hj
  rw [x,w] at v
  have k := p.line_lb (R:=R) hj hf hx m
  refine ⟨t.1,?_⟩
  change _ ≤ (atL (Vec.corner (Fan.rates p.book d) r (p.line R d)) j:ℤ)
  simp only [Spec.tick,Spec.portion,Spec.transfer,Fan.intercept,Spec.face] at v k ⊢
  linarith only [v,k]

theorem pixels_ok (h : Fan.Labels p.book) (z : s.Valid p) {F : ℤ} {L a b c R T V : ℕ}
    (pass : p.pixels F L a b c R T V = true) :
    S*(s.fee p + L) ≤ S*(F+s.transfer R+s.next.transfer T+s.next.next.transfer V) +
      p.book.W s.l*a + p.book.W s.m*b + p.book.W s.n*c := by
  simp only [pixels,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,ht⟩,ch⟩ := pass
  have hi := Face3.index z.1
  have e := Face3.hit z.1
  have u := corner_lb h z hi (d:=0) (by rw [e];rfl) ha R
  have v := corner_lb h z.rot hi (d:=1) (by rw [e];rfl) hb T
  have w := corner_lb h z.rot.rot hi (d:=2) (by rw [e];rfl) hc V
  have y := triple u.1 v.1 w.1 ch hi
  rw [Int.toNat_of_nonneg ht,target] at y
  have k := ((add_le_add (add_le_add u.2 v.2) w.2).trans y)
  simp only [Spec.tick,Spec.next,Spec.fee] at k ⊢
  linarith only [k]
end Rates
end T31.Rims
