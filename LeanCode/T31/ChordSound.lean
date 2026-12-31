module
public import T31.Chord13
public import T31.Equate13
@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.ChordSound
open CAP Speed Lanes G16.Chord
open Words hiding point slope

theorem ge_iff {n x y : ℕ} {a b : ℕ → ℕ} (hx : x = packSum 96 n a) (hy : y = packSum 96 n b)
    (fa : ∀ i<n, a i < 2^95) (fb : ∀ i<n, b i < 2^95) :
    G.allGE n x y = true ↔ ∀ i<n, b i ≤ a i := by
  refine ⟨all_le hx hy fa fb,fun h => ?_⟩
  rw [G.allGE,Nat.beq_eq]
  change F.high n &&& (F.high n + x - y) = F.high n
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases g : (F.high n).testBit j = true
  · have lim : F.high n < 2^(96*n) := by
      rw [high_eq]; exact packSum_lt _ _ _ (by intros; decide)
    have hi : j/96 < n := by
      by_contra q
      have u : 96*n ≤ j := by omega
      rw [Nat.testBit_lt_two_pow (lim.trans_le (Nat.pow_le_pow_right (by decide) u))] at g
      contradiction
    have e := slot_bit 96 (F.high n) (j/96) (j%96)
    rw [Nat.div_add_mod,g,high_eq,slot_packSum _ _ _ (by intros; decide) _ hi,
        Nat.testBit_two_pow,decide_eq_true (show j%96 < 96 by omega),Bool.true_and] at e
    have s : j = 96*(j/96)+95 := by
      have : 95=j%96 := of_decide_eq_true e
      omega
    rw [g]
    exact s.symm ▸ (flag_ge hx hy fa fb hi).mpr (h _ hi)
  · simp [Nat.testBit_and,show (F.high n).testBit j = false by cases u : (F.high n).testBit j <;> simp_all]

abbrev Page := G16.Star.Page
structure Safe (d : Page) : Prop where
  f : Small 972 d.geom.f
  x : Small 972 d.geom.x
  l : Small 972 d.L
  r : Small 972 d.R
  o : Small 162 d.O
  g : guarded d.U d.n = true

def Pays (d : Page) (w b a : ℕ) :=
  ∀ j<972, 10000000*((G.get a (5-j/162)+G.H2)+G.get d.O (j%162)) ≤
    w * G.get d.geom.x j + 10000000*((G.get d.geom.f j + (G.get d.L j + G.get d.R j)) + b)
def Check (d : Page) (w b a : ℕ) :=
  G.allGE 972 (w*d.geom.x + 10000000*((d.geom.f+(d.L+d.R))+G.ones 972*b))
    (10000000*((G16.Star.spread a 6 + G.H2*G.ones 972)+G16.Star.fan d.O)) = true

theorem check_iff {d : Page} {w b a : ℕ} (s : Safe d) (hw : w<2^47) (hb : b<2^47)
    (ha : Small 6 a) : Check d w b a ↔ Pays d w b a := by
  have t : w*d.geom.x + 10000000*((d.geom.f+(d.L+d.R))+G.ones 972*b) =
      packSum 96 972 (fun j => w * G.get d.geom.x j +
        10000000*((G.get d.geom.f j + (G.get d.L j + G.get d.R j)) + b)) := by
    rw [packSum_add,packSum_mul,packSum_mul,packSum_add,packSum_add,packSum_add,
        ← rep s.x.1,← rep s.f.1,← rep s.l.1,← rep s.r.1,scalar]
  have z : 10000000*((G16.Star.spread a 6 + G.H2*G.ones 972)+G16.Star.fan d.O) =
      packSum 96 972 (fun j => 10000000*((G.get a (5-j/162)+G.H2)+G.get d.O (j%162))) := by
    rw [G16.spread_eq,Sprint.spread_eq,show G16.Star.fan d.O = Sprint.fan d.O by rfl,Sprint.fan_eq]
    change 10000000*((G.wide6 a 6 * G.ones 162 + G.H2*G.ones 972)+G.replicateRows d.O 162 6) = _
    rw [packSum_mul,packSum_add,packSum_add,sixRows,scalar',spread_repeat (by decide) s.o.1]
  exact ge_iff t z (fun j hj => by
      have := upper47 hw (s.x.2 j hj)
      have := s.f.2 j hj; have := s.l.2 j hj; have := s.r.2 j hj; omega)
    (fun j hj => by
      have := s.o.2 (j%162) (by omega)
      have := ha.2 (5-j/162) (by omega)
      unfold G.H2;omega)

theorem slope_lt (t : ℕ) : slope t < 2^32 := slot_lt 32 t 0

theorem endpoint {d : Page} {t : ℕ} (s : Safe d) (h : point d t = true) :
    Small 6 (height t) ∧ Pays d (slope t) G.H (height t) := by
  rw [point,Bool.and_eq_true] at h
  have v := small_of (show G.narrow 6 (height t) = true from h.1)
  exact ⟨v,(check_iff s ((slope_lt _).trans (by decide)) (by decide) v).mp h.2⟩

theorem small32 {a b : ℕ} (ha : a<2^32) (hb : b<2^47) : a*b ≤ 2^79 :=
  (Nat.mul_le_mul ha.le hb.le).trans (by decide)
theorem mix {u v w A B x b : ℕ} (hv : v<2^32) (hw : w≤v)
    (hA : Small 6 A) (hB : Small 6 B) (hx : Small 6 x) (hb : b<2^47)
    (h : G.allGE 6 ((v-w)*A+(w-u)*B+G.ones 6*((v-u)*b)) ((v-u)*(x+G.ones 6*G.H)) = true) :
    ∀ j<6, (v-u)*(G.get x j+G.H) ≤ (v-w)*G.get A j + (w-u)*G.get B j + (v-u)*b := by
  have l : (v-w)*A+(w-u)*B+G.ones 6*((v-u)*b) =
      packSum 96 6 (fun j => (v-w)*G.get A j + (w-u)*G.get B j + (v-u)*b) := by
    rw [packSum_add,packSum_add,packSum_mul,packSum_mul,← rep hA.1,← rep hB.1,scalar]
  have r : (v-u)*(x+G.ones 6*G.H) = packSum 96 6 (fun j => (v-u)*(G.get x j+G.H)) := by
    rw [packSum_mul,packSum_add,← rep hx.1,scalar]
  exact all_le l r (fun j hj => by
    have := small32 (show v-w<2^32 by omega) (hA.2 j hj)
    have := small32 (show w-u<2^32 by omega) (hB.2 j hj)
    have := small32 (show v-u<2^32 by omega) hb
    omega) (fun j hj => by
      have := small32 (show v-u<2^32 by omega) (hx.2 j hj)
      have := small32 (show v-u<2^32 by omega) (show G.H<2^47 by decide)
      rw [Nat.mul_add];omega) h

theorem secant (u v w A B x b f y r : ℕ) (hu : u ≤ w) (hv : w ≤ v) (hd : u < v)
    (a : 10000000*((A+G.H2)+r) ≤ u*y+10000000*(f+G.H))
    (c : 10000000*((B+G.H2)+r) ≤ v*y+10000000*(f+G.H))
    (m : (v-u)*(x+G.H) ≤ (v-w)*A+(w-u)*B+(v-u)*b) :
    10000000*((x+G.H2)+r) ≤ w*y+10000000*(f+b) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hd)
  have e : v-u = (v-w)+(w-u) := by omega
  have q : (v-u)*w = (v-w)*u+(w-u)*v := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hv
    rw [show u+i+j-u=i+j by omega,show u+i+j-(u+i)=j by omega,show u+i-u=i by omega]
    ring
  linarith only [Nat.mul_le_mul_left (v-w) a, Nat.mul_le_mul_left (w-u) c, m,
    congrArg (· * y) q, congrArg (fun z => z*(G.H2+r)) e, congrArg (fun z => z*(f+G.H)) e]

def Complete (d : Page) (k : ℕ) :=
  G.narrow 6 (block d.X k) = true ∧ Check d (G.slope d.U k) (G.bias d.U k) (block d.X k)

theorem chord {d : Page} {t z k : ℕ} (s : Safe d) (hk : k<d.n)
    (h : slope t < slope z) (p : point d t = true) (q : point d z = true)
    (g : G16.Chord.cmp d.U d.X (slope t) (slope z) (height t) (height z) k = true) :
    Complete d k := by
  obtain ⟨ta,pa⟩ := endpoint s p
  obtain ⟨tb,pb⟩ := endpoint s q
  obtain ⟨hw,hb⟩ := good s.g hk
  simp only [G16.Chord.cmp,Bool.and_eq_true,Nat.ble_eq] at g
  obtain ⟨⟨⟨lo,hi⟩,nx⟩,m⟩ := g
  have sm := small_of (show G.narrow 6 (block d.X k) = true from nx)
  refine ⟨nx,(check_iff s hw hb sm).mpr ?_⟩
  intro j hj
  have bounds := mix (u:=slope t) (w:=G.slope d.U k) (slope_lt z) hi ta tb sm hb m
  exact secant _ _ _ _ _ _ _ _ _ _ lo hi h (pa j hj) (pb j hj) (bounds (5-j/162) (by omega))

theorem read_all {n : ℕ} {p q : ℕ → Bool} (h : G16.Lanes.every p n = true)
    (f : ∀ i, p i = true → q i = true) : G16.Lanes.every q n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [G16.Lanes.every,Bool.and_eq_true] at h ⊢
    exact ⟨ih h.1,f _ h.2⟩

theorem walk {d : Page} (s : Safe d) {m i t : ℕ} (h : G16.Chord.run d m i t = true) :
    point d t = true ∧ ∀ k, i ≤ k → k < d.n → Complete d k := by
  induction m generalizing i t with
  | zero =>
    rw [G16.Chord.run,Bool.and_eq_true,Nat.beq_eq] at h
    exact ⟨h.2,by intros;omega⟩
  | succ m ih =>
    rw [G16.Chord.run,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq,G16.every_eq] at h
    obtain ⟨⟨⟨lt,p⟩,f⟩,r⟩ := h
    obtain ⟨q,g⟩ := ih r
    refine ⟨p,?_⟩
    intro k ki hk
    by_cases v : i+count t ≤ k
    · exact g k v hk
    apply chord s hk lt p q
    have z := all_true f (k-i) (by omega)
    rw [Nat.add_sub_of_le ki] at z
    exact z

theorem iterate {d : Page} {n : ℕ} (h : ∀ k<n, Complete d k) :
    G16.Star.test d.geom d.U d.O d.L d.R d.X n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [G16.Star.test,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨h n (by omega),ih (fun k hk => h k (by omega))⟩

theorem sound {d : Page} {a : ℕ} (h : G16.Chord.ready d a = true) : G16.Star.ready d = true := by
  rw [G16.Chord.ready,Bool.and_eq_true] at h
  rw [G16.Star.ready,Bool.and_eq_true]
  refine ⟨h.1,?_⟩
  have v := h.1
  simp only [Bool.and_eq_true] at v
  obtain ⟨⟨⟨⟨⟨⟨f,x⟩,_⟩,_⟩,⟨⟨o,l⟩,r⟩⟩,⟨⟨g,_⟩,_⟩⟩,_⟩ := v
  have s : Safe d := ⟨small_of f,small_of x,small_of l,small_of r,small_of o,g⟩
  exact iterate (d:=d) (fun k => (walk s h.2).2 k (Nat.zero_le k))

theorem paid {v : G16.Pane.Frame} {s : G16.Pane.Sheet} (h : G16.Chord.Paid v s) :
    v.Paid s := by
  obtain ⟨w,t,e⟩ := h
  refine ⟨w,read_all e ?_⟩
  intro i hi
  rw [Bool.and_eq_true] at hi ⊢
  exact ⟨hi.1,sound hi.2⟩
theorem done {s : G16.Pane.Sheet} {b : G16.Pane.Book} {l u : Nat}
    (h : G16.Chord.Done s b l u) : G16.Pane.Done s b l u :=
  fun i hl hu => paid (h i hl hu)
end T31.ChordSound
