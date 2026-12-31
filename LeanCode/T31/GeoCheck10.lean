module
public import T31.GeoTables10
public import T31.GeoHeight10
@[expose] public section
/-! # The check of one universal block
`blockChk` tests the tables `g`, the mask `ok` and the dead mask `z` of one block; `block_ok` proves `GeoSpec10`. -/
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face CaseGeometry
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
set_option linter.all false
set_option exponentiation.threshold 60000

/-! ## words -/
theorem P9.sub {x y b : ℕ} {f g : ℕ → ℕ} (h : P9 x b f) (k : P9 y b g) (le : ∀ n, n<729 → g n ≤ f n) :
    P9 (Nat.sub x y) b (fun n => f n - g n) := by
  refine ⟨?_,fun n hn => (Nat.sub_le _ _).trans_lt (h.2 n hn)⟩
  rw [h.1,k.1]
  exact pack_sub fun n hn => le n hn

theorem get_far {x n : ℕ} (h : Tight 64 729 x) (k : 729 ≤ n) : get 64 x n = 0 := by
  rw [← g64_eq]
  change (x >>> (64*n)) % 2^64 = 0
  have : x >>> (64*n) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    unfold Tight at h
    rw [← pow_mul] at h
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [this];rfl

theorem P9.shr {x b : ℕ} {f : ℕ → ℕ} (h : P9 x b f) (hb : b ≤ 64) (s : ℕ) :
    P9 (Nat.shiftRight x (Nat.mul 64 s)) b (fun n => get 64 x (n+s)) := by
  have T := h.tight hb
  have T' : Tight 64 729 (x >>> (64*s)) := by
    unfold Tight at *
    exact (Nat.shiftRight_le _ _).trans_lt T
  refine ⟨?_,fun n hn => ?_⟩
  · refine (pack_get T').symm.trans (pack_eq fun n hn => ?_)
    rw [get_sr,add_comm]
  · dsimp only
    by_cases u : n+s < 729
    · rw [h.at hb u];exact h.2 _ u
    · rw [get_far T (by omega)];positivity

/-- mask of `b` bits in every lane -/
def m729 (x b : ℕ) : Bool := included9 x (Nat.mul Node10.o729 (Nat.pred (Nat.pow 2 b)))
theorem m729_ok {x b : ℕ} (hb : b ≤ 64) (h : m729 x b = true) : P9 x b (get 64 x) := p9_mask hb h

/-! ## the tables of one block -/
structure Axis10 where
  (x : AxG) (wm W dt : ℕ) (T : List Tile10)
/-- `Q1 Q2 Q3 Q4` : angles and `D` at the nodes, scale `2^34`; `E0 E1 E2 E3` : fees per tile; `DM` : least `D` per
tile, scale `2^20`; `H` : heights; `zH zF` : the two kinds of dead cells. -/
structure Wit10 where
  (Q1 Q2 Q3 Q4 E0 E1 E2 E3 DM H zH zF : ℕ)

def allT (f : Tile10 → Bool) (L : List Tile10) : Bool := List.rec (motive := fun _ => Bool) true (fun t _ ih => f t && ih) L
theorem allT_ok {f : Tile10 → Bool} : ∀ {L : List Tile10}, allT f L = true → ∀ t ∈ L, f t = true
  | [],_,t,m => absurd m List.not_mem_nil
  | a::L,h,t,m => by
    have h : (f a && allT f L) = true := h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl|m
    · exact h.1
    · exact allT_ok h.2 t m

/-- the first cells of the tiles are `a, a+s, ...` up to 8 -/
def coverT (s : ℕ) (L : List Tile10) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun a => Nat.beq a 8) (fun t _ ih a => Nat.beq t.i a && ih (Nat.add a s)) L
theorem coverT_ok {s : ℕ} : ∀ {L : List Tile10} {a : ℕ}, coverT s L a = true → ∀ c, a ≤ c → c < 8 → ∃ t ∈ L, t.i ≤ c ∧ c < t.i+s
  | [],a,h,c,h1,h2 => by
    have : a = 8 := Nat.eq_of_beq_eq_true h
    omega
  | t::L,a,h,c,h1,h2 => by
    have h : (Nat.beq t.i a && coverT s L (a+s)) = true := h
    rw [Bool.and_eq_true] at h
    have e : t.i = a := Nat.eq_of_beq_eq_true h.1
    by_cases u : c < a+s
    · exact ⟨t,List.mem_cons_self,by omega,by omega⟩
    · obtain ⟨t',m,p⟩ := coverT_ok h.2 c (by omega) h2
      exact ⟨t',List.mem_cons_of_mem _ m,p⟩

def axis10Chk (u L b s : ℕ) (A : Axis10) : Bool :=
  axisChk u L b A.x A.wm A.W A.dt && coverT s A.T 0 && allT (tileChk L b s A.x) A.T

structure AxisR (d : Data) (l B s : ℕ) (A : Axis10) : Prop where
  ax : AxR d l B A.x A.wm A.W A.dt
  cover : ∀ c, c < 8 → ∃ t ∈ A.T, t.i ≤ c ∧ c < t.i+s
  tile : ∀ t ∈ A.T, 0 < t.s → 8*B+t.i+s ≤ 22*2^l ∧ t.i+s ≤ 8 ∧ t.OK (tileSeg A.x t.i s)

theorem axis10_ok {d : Data} (K : Knots d) {l B s : ℕ} {A : Axis10} (h : axis10Chk (2^l) (22*2^l) (8*B) s A = true) : AxisR d l B s A := by
  simp only [axis10Chk,Bool.and_eq_true] at h
  have a := axisChk_ok K h.1.1
  exact ⟨a,fun c hc => coverT_ok h.1.2 c (by omega) hc,fun t m p => tileChk_ok a (allT_ok h.2 t m) p⟩

/-! ## fees of the tiles -/
def angT (al ah as ar bl bh b1 b2 b3 cl ch c1 c2 c3 gq W0 W1 W2 e P : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.mul (ownN al bl bh cl ch) 1152921504606846976) W0)
    (Nat.mul (offN bl bh b1 b2 b3 al ah cl ch as ar gq) W1)) (Nat.mul (offN cl ch c1 c2 c3 al ah bl bh as ar gq) W2)) (Nat.mul e P)

def stepT (xl xh yzl yzh dt dm E : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.mul dt (Nat.add (Nat.sub (Nat.mul xh QQ) yzl) (Nat.sub yzh (Nat.mul xl QQ)))) (Nat.mul 67108864 dm))
    (Nat.mul (Nat.mul 268435456 E) dm)

def feeT (W0 W1 W2 d0 d1 d2 F0 F1 F2 : ℕ) (x y z : Tile10) (dm e0 e1 e2 e3 : ℕ) : Bool :=
  x.use fun _ xl xh xs xr x1 x2 x3 => y.use fun _ yl yh ys yr y1 y2 y3 => z.use fun _ zl zh zs zr z1 z2 z3 =>
  bindN (Nat.mul (Nat.mul (Nat.mul dm dm) dm) 72057594037927936) fun P =>
  bindN (Nat.mul yl zl) fun yzl => bindN (Nat.mul yh zh) fun yzh =>
  bindN (gapT (Nat.mul xl QQ) (Nat.mul xh QQ) yzl yzh) fun G =>
  bindN (Nat.add (Nat.div (Nat.sub (Nat.mul ys zs) (Nat.mul G G)) 1099511627776) 1) fun gq =>
  Nat.blt 0 xs && Nat.blt 0 ys && Nat.blt 0 zs && Nat.blt 0 dm &&
  angT xl xh xs xr yl yh y1 y2 y3 zl zh z1 z2 z3 gq W0 W1 W2 e0 P &&
  angT yl yh ys yr zl zh z1 z2 z3 xl xh x1 x2 x3 gq W1 W2 W0 e1 P &&
  angT zl zh zs zr xl xh x1 x2 x3 yl yh y1 y2 y3 gq W2 W0 W1 e2 P &&
  Nat.ble (Nat.add (Nat.add (Nat.mul (detN xl ys zs yh zh gq) W0) (Nat.mul (detN yl zs xs zh xh gq) W1)) (Nat.mul (detN zl xs ys xh yh gq) W2))
    (Nat.mul e3 P) &&
  stepT xl xh yzl yzh d0 dm F0 && stepT yl yh (Nat.mul zl xl) (Nat.mul zh xh) d1 dm F1 &&
  stepT zl zh (Nat.mul xl yl) (Nat.mul xh yh) d2 dm F2

def cmask : ℕ → ℕ
  | 0 => 1
  | 1 => 3721073672773828599745611267
  | 2 => 28512752820902047718439460288931628147264845623283584797249019066220236989030735375
  | _ => 1138378040600449883320208293900871920131919130491047047843979731337531493822059220544090285443604527317823014149218540415353421280383859590722967261052631400212669064470330213907844743198277375
theorem cmask_ok : ∀ m, m<4 → ∀ a, a<2^m → ∀ b, b<2^m → ∀ c, c<2^m → (cmask m).testBit (81*a+9*b+c) = true := by decide +kernel

def feeLoop (cm ok : ℕ) (A0 A1 A2 : Axis10) (F0 F1 F2 : ℕ) (w : Wit10) : Bool :=
  allT (fun x => allT (fun y => allT (fun z => bindN (Nat.add (Nat.add (Nat.mul 81 x.i) (Nat.mul 9 y.i)) z.i) fun n =>
    Nat.beq (Nat.land (Nat.shiftRight ok n) cm) 0 ||
      feeT A0.W A1.W A2.W A0.dt A1.dt A2.dt F0 F1 F2 x y z (g64 w.DM n) (g64 w.E0 n) (g64 w.E1 n) (g64 w.E2 n) (g64 w.E3 n)) A2.T) A1.T) A0.T

/-- the content of `feeT` -/
structure FeeOK (A0 A1 A2 : Axis10) (F0 F1 F2 : ℕ) (x y z : Tile10) (gq dm e0 e1 e2 e3 : ℕ) : Prop where
  sx : 0 < x.s
  sy : 0 < y.s
  sz : 0 < z.s
  pos : 0 < dm
  g : Nat.mul y.s z.s ≤ Nat.add (Nat.mul (Nat.mul gq QQ) QQ)
      (Nat.mul (gapT (Nat.mul x.lo QQ) (Nat.mul x.hi QQ) (Nat.mul y.lo z.lo) (Nat.mul y.hi z.hi))
        (gapT (Nat.mul x.lo QQ) (Nat.mul x.hi QQ) (Nat.mul y.lo z.lo) (Nat.mul y.hi z.hi)))
  f0 : (ownN x.lo y.lo y.hi z.lo z.hi*QQ^3)*A0.W + offN y.lo y.hi y.c1 y.ch y.cl x.lo x.hi z.lo z.hi x.s x.r gq*A1.W +
      offN z.lo z.hi z.c1 z.ch z.cl x.lo x.hi y.lo y.hi x.s x.r gq*A2.W ≤ e0*dm^3*2^16*QQ^2
  f1 : (ownN y.lo z.lo z.hi x.lo x.hi*QQ^3)*A1.W + offN z.lo z.hi z.c1 z.ch z.cl y.lo y.hi x.lo x.hi y.s y.r gq*A2.W +
      offN x.lo x.hi x.c1 x.ch x.cl y.lo y.hi z.lo z.hi y.s y.r gq*A0.W ≤ e1*dm^3*2^16*QQ^2
  f2 : (ownN z.lo x.lo x.hi y.lo y.hi*QQ^3)*A2.W + offN x.lo x.hi x.c1 x.ch x.cl z.lo z.hi y.lo y.hi z.s z.r gq*A0.W +
      offN y.lo y.hi y.c1 y.ch y.cl z.lo z.hi x.lo x.hi z.s z.r gq*A1.W ≤ e2*dm^3*2^16*QQ^2
  f3 : detN x.lo y.s z.s y.hi z.hi gq*A0.W + detN y.lo z.s x.s z.hi x.hi gq*A1.W + detN z.lo x.s y.s x.hi y.hi gq*A2.W ≤
      e3*dm^3*2^16*QQ^2
  s0 : stepT x.lo x.hi (y.lo*z.lo) (y.hi*z.hi) A0.dt dm F0 = true
  s1 : stepT y.lo y.hi (z.lo*x.lo) (z.hi*x.hi) A1.dt dm F1 = true
  s2 : stepT z.lo z.hi (x.lo*y.lo) (x.hi*y.hi) A2.dt dm F2 = true

theorem feeT_ok {A0 A1 A2 : Axis10} {F0 F1 F2 : ℕ} {x y z : Tile10} {dm e0 e1 e2 e3 : ℕ}
    (h : feeT A0.W A1.W A2.W A0.dt A1.dt A2.dt F0 F1 F2 x y z dm e0 e1 e2 e3 = true) :
    ∃ gq, FeeOK A0 A1 A2 F0 F1 F2 x y z gq dm e0 e1 e2 e3 := by
  unfold feeT at h
  rw [Tile10.use_eq] at h
  try dsimp only at h
  rw [Tile10.use_eq] at h
  try dsimp only at h
  rw [Tile10.use_eq] at h
  try dsimp only at h
  rw [bindN_eq,bindN_eq,bindN_eq,bindN_eq,bindN_eq] at h
  simp only [Bool.and_eq_true,angT,Nat.ble_eq,Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩ := h
  have q3 : (1152921504606846976:ℕ) = QQ^3 := by unfold QQ;norm_num
  have eP (e : ℕ) : Nat.mul e (Nat.mul (Nat.mul (Nat.mul dm dm) dm) 72057594037927936) = e*dm^3*2^16*QQ^2 := by
    change e*(dm*dm*dm*72057594037927936) = _
    unfold QQ;ring
  rw [q3,eP] at h5 h6 h7
  rw [eP] at h8
  refine ⟨_,h1,h2,h3,h4,?_,h5,h6,h7,h8,h9,h10,h11⟩
  generalize gapT (Nat.mul x.lo QQ) (Nat.mul x.hi QQ) (Nat.mul y.lo z.lo) (Nat.mul y.hi z.hi) = G
  have m := Nat.div_add_mod (Nat.sub (Nat.mul y.s z.s) (Nat.mul G G)) 1099511627776
  have m' := Nat.mod_lt (Nat.sub (Nat.mul y.s z.s) (Nat.mul G G)) (show 0 < 1099511627776 by norm_num)
  change Nat.mul y.s z.s ≤ (((Nat.sub (Nat.mul y.s z.s) (Nat.mul G G))/1099511627776+1)*1048576)*1048576 + Nat.mul G G
  have e : Nat.sub (Nat.mul y.s z.s) (Nat.mul G G) = Nat.mul y.s z.s - Nat.mul G G := rfl
  omega

theorem feeLoop_ok {m s ok : ℕ} (hs : s = 2^m) (hm : m < 4) {A0 A1 A2 : Axis10} {F0 F1 F2 : ℕ} {w : Wit10}
    (h : feeLoop (cmask m) ok A0 A1 A2 F0 F1 F2 w = true) {i j k : ℕ} (b : bit ok i j k) {x y z : Tile10}
    (mx : x ∈ A0.T) (my : y ∈ A1.T) (mz : z ∈ A2.T) (x0 : x.i ≤ i) (x1 : i < x.i+s) (y0 : y.i ≤ j) (y1 : j < y.i+s)
    (z0 : z.i ≤ k) (z1 : k < z.i+s) : ∃ gq, FeeOK A0 A1 A2 F0 F1 F2 x y z gq (get 64 w.DM (81*x.i+9*y.i+z.i))
      (get 64 w.E0 (81*x.i+9*y.i+z.i)) (get 64 w.E1 (81*x.i+9*y.i+z.i)) (get 64 w.E2 (81*x.i+9*y.i+z.i)) (get 64 w.E3 (81*x.i+9*y.i+z.i)) := by
  have h := allT_ok (allT_ok (allT_ok h x mx) y my) z mz
  try dsimp only at h
  rw [bindN_eq,Bool.or_eq_true] at h
  have h := h.resolve_left (fun e => land_ne (m := ok) (M := cmask m) (s := 81*x.i+9*y.i+z.i) (n := 81*(i-x.i)+9*(j-y.i)+(k-z.i)) (by
    unfold bit at b;rw [← b];congr 1;omega) (cmask_ok m hm _ (by omega) _ (by omega) _ (by omega)) (Nat.eq_of_beq_eq_true e))
  rw [g64_eq,g64_eq,g64_eq,g64_eq,g64_eq] at h
  exact feeT_ok h

/-! ## the largest step of `D` -/
theorem step_real {t t' a b D D' q dt N dm e : ℝ} (q0 : 0 < q) (hdm : 0 < dm) (hD : dm/q ≤ D) (hD' : dm/q ≤ D')
    (s : D^2 = dq t a b) (s' : D'^2 = dq t' a b) (up : t' ≤ t) (hd : 2^34*(t-t') ≤ dt)
    (n1 : |q^2*(t-a*b)| ≤ N) (n2 : |q^2*(t'-a*b)| ≤ N) (h : dt*N + 64*q*dm ≤ e*q*dm) :
    2^34*|D'-D| + 64 ≤ e := by
  have p : 0 < dm/q := by positivity
  have k : (D'-D)*(D'+D) = (t-t')*((t-a*b)+(t'-a*b)) := by
    have : (D'-D)*(D'+D) = D'^2 - D^2 := by ring
    rw [this,s,s'];unfold dq;ring
  have k1 : |D'-D| * (D'+D) = (t-t')*|(t-a*b)+(t'-a*b)| := by
    rw [← abs_of_nonneg (show 0 ≤ D'+D by linarith),← abs_mul,k,abs_mul,abs_of_nonneg (sub_nonneg.mpr up)]
  have k2 : q^2*|(t-a*b)+(t'-a*b)| ≤ 2*N := by
    have : q^2*|(t-a*b)+(t'-a*b)| = |q^2*(t-a*b)+q^2*(t'-a*b)| := by
      rw [← mul_add,abs_mul,abs_of_pos (by positivity : 0 < q^2)]
    rw [this]
    linarith only [abs_add_le (q^2*(t-a*b)) (q^2*(t'-a*b)),n1,n2]
  have k3 : |D'-D| * (2*(dm/q)) ≤ |D'-D| * (D'+D) := mul_le_mul_of_nonneg_left (by linarith only [hD,hD']) (abs_nonneg _)
  rw [k1] at k3
  have N0 : 0 ≤ N := (abs_nonneg _).trans n1
  have k4 : (2^34*(t-t'))*(q^2*|(t-a*b)+(t'-a*b)|) ≤ dt*(2*N) :=
    mul_le_mul hd k2 (by positivity) (le_trans (mul_nonneg (by norm_num) (sub_nonneg.mpr up)) hd)
  have k5 : 2^34*|D'-D| * (q*dm) ≤ dt*N := by
    have := mul_le_mul_of_nonneg_left k3 (show 0 ≤ 2^34*q^2 by positivity)
    have e1 : 2^34*q^2*(|D'-D| * (2*(dm/q))) = 2*(2^34*|D'-D| * (q*dm)) := by field_simp
    rw [e1] at this
    linarith only [this,k4]
  refine le_of_mul_le_mul_right (a := q*dm) ?_ (by positivity)
  linarith only [k5,h]

theorem gap_abs {l h m n : ℕ} {x : ℝ} {y : ℝ} (h1 : (l:ℝ) ≤ x) (h2 : x ≤ h) (h3 : (m:ℝ) ≤ y) (h4 : y ≤ n) :
    |x-y| ≤ ((Nat.add (Nat.sub h m) (Nat.sub n l):ℕ):ℝ) := by
  have a := monus_ge h m
  have b := monus_ge n l
  rw [Nat.add_eq,Nat.cast_add,abs_le]
  constructor
  · linarith only [a,b,h1,h2,h3,h4,nn (Nat.sub h m)]
  · linarith only [a,b,h1,h2,h3,h4,nn (Nat.sub n l)]

end
end T31.Node
