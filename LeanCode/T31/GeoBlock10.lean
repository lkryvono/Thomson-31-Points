module
public import T31.GeoCheck10
@[expose] public section
/-! # The check of one universal block, second part: `block_ok` -/
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face CaseGeometry
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192
set_option linter.all false
set_option exponentiation.threshold 60000

/-! ## shapes of the words -/
def digOf (g : Node10.Geo) : DigGeo :=
  ⟨fun i => get 64 g.t0 (9*i),fun i => get 64 g.t1 (1*i),fun i => get 64 g.t2 (1*i),
   fun i => get 64 g.c0 (9*i),fun i => get 64 g.c1 (1*i),fun i => get 64 g.c2 (1*i),
   fun j k => get 64 g.p0 (9*j+1*k),fun i k => get 64 g.p1 (81*i+1*k),fun i j => get 64 g.p2 (81*i+9*j),
   fun j k => get 64 g.q0 (9*j+1*k),fun i k => get 64 g.q1 (81*i+1*k),fun i j => get 64 g.q2 (81*i+9*j),
   fun i j k => get 64 g.A (81*i+9*j+k),fun i j k => get 64 g.a0 (81*i+9*j+k),fun i j k => get 64 g.a1 (81*i+9*j+k),
   fun i j k => get 64 g.a2 (81*i+9*j+k),fun i j k => get 64 g.Dl (81*i+9*j+k),fun i j k => get 64 g.Dh (81*i+9*j+k)⟩

def lin (o x b : ℕ) : Bool := included9 x (Nat.mul o (Nat.pred (Nat.pow 2 b)))
def pla (o o' x b : ℕ) : Bool := included9 x (Nat.mul o (Nat.mul o' (Nat.pred (Nat.pow 2 b))))

theorem r1 : Node10.o1 = rep (64*1) 9 := by decide +kernel
theorem r9 : Node10.o9 = rep (64*9) 9 := by decide +kernel
theorem r81 : Node10.o81 = rep (64*81) 9 := by decide +kernel

def shapeChk (g : Node10.Geo) : Bool :=
  lin Node10.o9 g.t0 28 && lin Node10.o1 g.t1 28 && lin Node10.o9 g.t1s 28 && lin Node10.o1 g.t2 28 &&
  lin Node10.o9 g.c0 28 && lin Node10.o1 g.c1 28 && lin Node10.o1 g.c2 28 &&
  pla Node10.o9 Node10.o1 g.p0 29 && pla Node10.o81 Node10.o1 g.p1 29 && pla Node10.o81 Node10.o9 g.p2 29 &&
  pla Node10.o9 Node10.o1 g.q0 30 && pla Node10.o81 Node10.o1 g.q1 30 && pla Node10.o81 Node10.o9 g.q2 30 &&
  all9 (fun i => Nat.beq (g64 g.t1s (Nat.mul 9 i)) (g64 g.t1 (Nat.mul 1 i))) &&
  Nat.beq g.Pb (Nat.mul 16777216 (Nat.add (Nat.add (Nat.mul Node10.o81 g.p0) (Nat.mul Node10.o9 g.p1)) (Nat.mul Node10.o1 g.p2))) &&
  Nat.ble g.E0 134217728 && Nat.ble g.E1 134217728 && Nat.ble g.E2 134217728 &&
  m729 g.A 31 && m729 g.a0 30 && m729 g.a1 30 && m729 g.a2 30 && m729 g.Dl 28 && m729 g.Dh 29

theorem lin_ok {o x b s : ℕ} (r : o = rep (64*s) 9) (hs : 0<s) (hb : b ≤ 64) (h : lin o x b = true) :
    x = line s (fun i => get 64 x (s*i)) ∧ ∀ i, i<9 → get 64 x (s*i) < 2^b :=
  line_get hs hb (by unfold lin at h;rw [r] at h;exact h)
theorem pla_ok {o o' x b s t : ℕ} (r : o = rep (64*s) 9) (r' : o' = rep (64*t) 9) (ht : 0<t) (hs : 9*t ≤ s) (hb : b ≤ 64)
    (h : pla o o' x b = true) : x = plane s t (fun i j => get 64 x (s*i+t*j)) ∧ ∀ i j, i<9 → j<9 → get 64 x (s*i+t*j) < 2^b :=
  plane_get ht hs hb (by unfold pla at h;rw [r,r'] at h;exact h)

theorem shape_ok {g : Node10.Geo} (h : shapeChk g = true) : EncGeo g (digOf g) ∧ GeoCap10 g (digOf g) := by
  simp only [shapeChk,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩,h21⟩,h22⟩,h23⟩,h24⟩ := h
  have h1 := lin_ok r9 (by decide) (by decide) h1
  have h2 := lin_ok r1 (by decide) (by decide) h2
  have h3 := lin_ok r9 (by decide) (by decide) h3
  have h4 := lin_ok r1 (by decide) (by decide) h4
  have h5 := lin_ok r9 (by decide) (by decide) h5
  have h6 := lin_ok r1 (by decide) (by decide) h6
  have h7 := lin_ok r1 (by decide) (by decide) h7
  have h8 := pla_ok r9 r1 (by decide) (by decide) (by decide) h8
  have h9 := pla_ok r81 r1 (by decide) (by decide) (by decide) h9
  have h10 := pla_ok r81 r9 (by decide) (by decide) (by decide) h10
  have h11 := pla_ok r9 r1 (by decide) (by decide) (by decide) h11
  have h12 := pla_ok r81 r1 (by decide) (by decide) (by decide) h12
  have h13 := pla_ok r81 r9 (by decide) (by decide) (by decide) h13
  have h19 := m729_ok (by decide) h19
  have h20 := m729_ok (by decide) h20
  have h21 := m729_ok (by decide) h21
  have h22 := m729_ok (by decide) h22
  have h23 := m729_ok (by decide) h23
  have h24 := m729_ok (by decide) h24
  have two (b : ℕ) {n : ℕ} (k : n < 2^b) : n ≤ 2^b := k.le
  constructor
  · refine ⟨h1.1,h2.1,?_,h4.1,h5.1,h6.1,h7.1,h8.1,h9.1,h10.1,h11.1,h12.1,h13.1,cube_get (h19.tight (by decide)),
      cube_get (h20.tight (by decide)),cube_get (h21.tight (by decide)),cube_get (h22.tight (by decide)),
      cube_get (h23.tight (by decide)),cube_get (h24.tight (by decide)),?_,fun i j k hi hj hk => (h23.2 _ (by omega)).trans (by decide)⟩
    · refine h3.1.trans (pack_eq fun i hi => ?_)
      have := all9_ok h14 i hi
      have := Nat.eq_of_beq_eq_true this
      rwa [g64_eq,g64_eq] at this
    · have e : g.Pb = 16777216*(Node10.o81*g.p0+Node10.o9*g.p1+Node10.o1*g.p2) := Nat.eq_of_beq_eq_true h15
      rw [e]
      nth_rewrite 1 [h8.1]
      nth_rewrite 1 [h9.1]
      nth_rewrite 1 [h10.1]
      rw [ones81,ones9,ones1,takeX,takeY,takeZ,cube_add,cube_add,cube_scale]
      refine cube_congr fun i j k _ _ _ => ?_
      simp only [digOf,one_mul]
      rfl
  · refine ⟨fun i hi => (h1.2 i hi).le,fun i hi => (h2.2 i hi).le,fun i hi => (h4.2 i hi).le,fun i hi => (h5.2 i hi).le,
      fun i hi => (h6.2 i hi).le,fun i hi => (h7.2 i hi).le,fun i j hi hj => (h8.2 i j hi hj).le,fun i j hi hj => (h9.2 i j hi hj).le,
      fun i j hi hj => (h10.2 i j hi hj).le,fun i j hi hj => (h11.2 i j hi hj).le,fun i j hi hj => (h12.2 i j hi hj).le,
      fun i j hi hj => (h13.2 i j hi hj).le,fun i j k hi hj hk => (h20.2 _ (by omega)).le,fun i j k hi hj hk => (h21.2 _ (by omega)).le,
      fun i j k hi hj hk => (h22.2 _ (by omega)).le,fun i j k hi hj hk => (h19.2 _ (by omega)).le,fun i j k hi hj hk => (h23.2 _ (by omega)).le,
      fun i j k hi hj hk => (h24.2 _ (by omega)).le,Nat.ble_eq.mp h16,Nat.ble_eq.mp h17,Nat.ble_eq.mp h18⟩

/-! ## comparison of the words -/
def upto (f : ℕ → Bool) (n : ℕ) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun k ih => f (Nat.succ k) && ih) n
theorem upto_ok {f : ℕ → Bool} : ∀ {n : ℕ}, upto f n = true → ∀ i, i ≤ n → f i = true
  | 0,h,i,hi => by obtain rfl : i = 0 := by omega
                   exact h
  | n+1,h,i,hi => by
    have h : (f (n+1) && upto f n) = true := h
    rw [Bool.and_eq_true] at h
    rcases hi.lt_or_eq with u|rfl
    · exact upto_ok h.2 i (by omega)
    · exact h.1

/-- `R` after a shift by `t` lanes is at least `E` -/
def shGe (R E t : ℕ) : Bool := ge729 (Nat.shiftRight R (Nat.mul 64 t)) E
theorem shGe_ok {R E b t : ℕ} {f g : ℕ → ℕ} (hR : P9 R 63 f) (hE : P9 E 63 g) (h : shGe R E t = true) {n : ℕ}
    (k : n+t < 729) : g n ≤ f (n+t) := by
  have := ge729_ok (hR.shr (by decide) t) hE h n (by omega)
  rwa [hR.at (by decide) k] at this

def wordChk (w : Wit10) : Bool :=
  m729 w.Q1 36 && m729 w.Q2 36 && m729 w.Q3 36 && m729 w.Q4 36 && m729 w.E0 40 && m729 w.E1 40 && m729 w.E2 40 && m729 w.E3 40 &&
  m729 w.DM 21 && m729 w.H 41

def offs (s : ℕ) (f : ℕ → Bool) : Bool :=
  upto (fun a => upto (fun b => upto (fun c => bindN (Nat.add (Nat.add (Nat.mul 81 a) (Nat.mul 9 b)) c) f) s) s) s
theorem offs_ok {s : ℕ} {f : ℕ → Bool} (h : offs s f = true) {a b c : ℕ} (ha : a ≤ s) (hb : b ≤ s) (hc : c ≤ s) :
    f (81*a+9*b+c) = true := by
  have := upto_ok (upto_ok (upto_ok h a ha) b hb) c hc
  rwa [bindN_eq] at this

def tabChk (s : ℕ) (g : Node10.Geo) (w : Wit10) : Bool :=
  ge729 (Nat.add (Nat.add w.Q1 w.Q2) w.Q3) (Nat.mul g.A (Nat.pow 2 6)) && ge729 w.Q4 (Nat.mul g.Dl (Nat.pow 2 6)) &&
  ge729 (Nat.add (Nat.mul g.Dl (Nat.pow 2 6)) (Nat.mul 63 Node10.o729)) w.Q4 &&
  bindN (Nat.mul g.a0 (Nat.pow 2 6)) (fun a0 => ge729 w.Q1 a0 && bindN (Nat.sub w.Q1 a0) fun R => offs s (shGe R w.E0)) &&
  bindN (Nat.mul g.a1 (Nat.pow 2 6)) (fun a0 => ge729 w.Q2 a0 && bindN (Nat.sub w.Q2 a0) fun R => offs s (shGe R w.E1)) &&
  bindN (Nat.mul g.a2 (Nat.pow 2 6)) (fun a0 => ge729 w.Q3 a0 && bindN (Nat.sub w.Q3 a0) fun R => offs s (shGe R w.E2)) &&
  bindN (Nat.mul g.Dh (Nat.pow 2 6)) (fun D => bindN (Nat.add w.Q4 (Nat.mul 1 Node10.o729)) fun q => ge729 D q &&
    bindN (Nat.sub D q) fun R => offs s (shGe R w.E3)) &&
  bindN (Nat.mul w.DM (Nat.pow 2 14)) fun M => upto (fun a => upto (fun b => upto (fun c =>
    bindN (Nat.add (Nat.add (Nat.mul 81 (Nat.mul a s)) (Nat.mul 9 (Nat.mul b s))) (Nat.mul c s)) (shGe w.Q4 M)) 1) 1) 1

def Lower (Q a E : ℕ) (s : ℕ) : Prop := ∀ a' b c n, a' ≤ s → b ≤ s → c ≤ s → n+(81*a'+9*b+c) < 729 →
  get 64 a (n+(81*a'+9*b+c))*2^6 + get 64 E n ≤ get 64 Q (n+(81*a'+9*b+c))

structure TabOK (s : ℕ) (g : Node10.Geo) (w : Wit10) : Prop where
  A : ∀ n, n<729 → get 64 g.A n*2^6 ≤ get 64 w.Q1 n + get 64 w.Q2 n + get 64 w.Q3 n
  Dl : ∀ n, n<729 → get 64 g.Dl n*2^6 ≤ get 64 w.Q4 n
  Dl' : ∀ n, n<729 → get 64 w.Q4 n ≤ get 64 g.Dl n*2^6 + 63
  a0 : Lower w.Q1 g.a0 w.E0 s
  a1 : Lower w.Q2 g.a1 w.E1 s
  a2 : Lower w.Q3 g.a2 w.E2 s
  Dh : ∀ a' b c n, a' ≤ s → b ≤ s → c ≤ s → n+(81*a'+9*b+c) < 729 →
    get 64 w.Q4 (n+(81*a'+9*b+c)) + 1 + get 64 w.E3 n ≤ get 64 g.Dh (n+(81*a'+9*b+c))*2^6
  DM : ∀ a' b c n, a' ≤ 1 → b ≤ 1 → c ≤ 1 → n+(81*(a'*s)+9*(b*s)+c*s) < 729 →
    get 64 w.DM n*2^14 ≤ get 64 w.Q4 (n+(81*(a'*s)+9*(b*s)+c*s))

theorem lower_ok {Q a E s : ℕ} (hQ : P9 Q 36 (get 64 Q)) (ha : P9 a 30 (get 64 a)) (hE : P9 E 40 (get 64 E))
    (h : bindN (Nat.mul a (Nat.pow 2 6)) (fun a0 => ge729 Q a0 && bindN (Nat.sub Q a0) fun R => offs s (shGe R E)) = true) :
    Lower Q a E s := by
  rw [bindN_eq,Bool.and_eq_true,bindN_eq] at h
  have a' := ha.mul 6
  have c := ge729_ok (hQ.weak (by decide)) (a'.weak (by decide)) h.1
  have R := (hQ.weak (by decide : 36 ≤ 63)).sub (a'.weak (by decide)) c
  intro x y z n hx hy hz k
  have e := shGe_ok (b := 0) R (hE.weak (by decide)) (offs_ok h.2 hx hy hz) k
  have := c _ k
  try dsimp only at e this
  omega

theorem tab_ok {s : ℕ} {g : Node10.Geo} {w : Wit10} (hg : shapeChk g = true) (hw : wordChk w = true) (h : tabChk s g w = true) :
    TabOK s g w := by
  simp only [shapeChk,Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨⟨_,g1⟩,g2⟩,g3⟩,g4⟩,g5⟩,g6⟩ := hg
  simp only [wordChk,Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨w1,w2⟩,w3⟩,w4⟩,w5⟩,w6⟩,w7⟩,w8⟩,w9⟩,w10⟩ := hw
  have g1 := m729_ok (by decide) g1
  have g2 := m729_ok (by decide) g2
  have g3 := m729_ok (by decide) g3
  have g4 := m729_ok (by decide) g4
  have g5 := m729_ok (by decide) g5
  have g6 := m729_ok (by decide) g6
  have w1 := m729_ok (by decide) w1
  have w2 := m729_ok (by decide) w2
  have w3 := m729_ok (by decide) w3
  have w4 := m729_ok (by decide) w4
  have w5 := m729_ok (by decide) w5
  have w6 := m729_ok (by decide) w6
  have w7 := m729_ok (by decide) w7
  have w8 := m729_ok (by decide) w8
  have w9 := m729_ok (by decide) w9
  unfold tabChk at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  have C (c b : ℕ) (hc : c < 2^b) : P9 (Nat.mul c Node10.o729) b (fun _ => c) := ⟨const729 c,fun _ _ => hc⟩
  refine ⟨?_,?_,?_,lower_ok w1 g2 w5 h4,lower_ok w2 g3 w6 h5,lower_ok w3 g4 w7 h6,?_,?_⟩
  · exact ge729_ok (((w1.add w2).add (w3.weak (by decide))).weak (by decide)) ((g1.mul 6).weak (by decide)) h1
  · exact ge729_ok (w4.weak (by decide)) ((g5.mul 6).weak (by decide)) h2
  · exact ge729_ok (((g5.mul 6).add (C 63 34 (by decide))).weak (by decide)) (w4.weak (by decide)) h3
  · rw [bindN_eq,bindN_eq,Bool.and_eq_true,bindN_eq] at h7
    have D := (g6.mul 6).weak (show 29+6 ≤ 63 by decide)
    have q := (w4.add (C 1 36 (by decide))).weak (show 36+1 ≤ 63 by decide)
    have c := ge729_ok D q h7.1
    have R := D.sub q c
    intro x y z n hx hy hz k
    have e := shGe_ok (b := 0) R (w8.weak (by decide)) (offs_ok h7.2 hx hy hz) k
    have := c _ k
    try dsimp only at e this
    omega
  · rw [bindN_eq] at h8
    intro x y z n hx hy hz k
    have e := upto_ok (upto_ok (upto_ok h8 x hx) y hy) z hz
    rw [bindN_eq] at e
    exact shGe_ok (b := 0) (w4.weak (by decide)) ((w9.mul 14).weak (by decide)) e k

end
end T31.Node
