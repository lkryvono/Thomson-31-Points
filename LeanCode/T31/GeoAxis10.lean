module
public import T31.GeoTile10
@[expose] public section
/-! # One axis of a universal block: nodes, tiles, and the tables of one or two axes -/
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face CaseGeometry
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option linter.all false

/-- the 23 knots of the chord axis, in units of `10^-11`, lanes of 64 bits -/
def KN31 : ℕ := 752455942482942746447061311199173333741551364175949079528897625679653077143760331270764121655727932321519363851506190909701625353725841104204229643515511946780780840457609752236540110664321309203776291390394789762234190198852954535415806404789428761731154293177630445699745792725888513629019197281856112318587174441419455339216622055089661426010935105920365471370248760078507040417993287814082537898603651263006350788142385121980000000
def kn (k : ℕ) : ℕ := g64 KN31 k
def Knots (d : Data) : Prop := ∀ k, k ≤ 22 → geometry d k = kn k

def tickU (u n : ℕ) : ℕ := Nat.add (kn (Nat.div n u)) (Nat.div (Nat.mul (Nat.sub (kn (Nat.succ (Nat.div n u))) (kn (Nat.div n u))) (Nat.mod n u)) u)

theorem pos_tick {d : Data} (K : Knots d) {l n : ℕ} (h : n ≤ 22*2^l) : pos d l n = (tickU (2^l) n : ℝ)/scale := by
  have u : 0 < 2^l := by positivity
  unfold pos
  dsimp only
  congr 2
  change _ = kn (n/2^l) + (kn (n/2^l+1) - kn (n/2^l))*(n%2^l)/2^l
  rcases h.lt_or_eq with g|rfl
  · have b : n/2^l < 22 := (Nat.div_lt_iff_lt_mul u).mpr g
    rw [K _ (by omega),K _ (by omega)]
  · rw [Nat.mul_div_cancel _ u,Nat.mul_mod_left,K 22 le_rfl]
    simp only [mul_zero,Nat.zero_div]

def all8 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7
def all9 (f : ℕ → Bool) : Bool := all8 f && f 8
theorem all8_ok {f : ℕ → Bool} (h : all8 f = true) : ∀ i, i<8 → f i = true := by
  simp only [all8,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := h
  intro i hi
  interval_cases i
  exacts [h0,h1,h2,h3,h4,h5,h6,h7]
theorem all9_ok {f : ℕ → Bool} (h : all9 f = true) : ∀ i, i<9 → f i = true := by
  simp only [all9,Bool.and_eq_true] at h
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with u|rfl
  · exact all8_ok h.1 i u
  · exact h.2

/-- `L = 22 2^l`, `u = 2^l`, `b = 8 B`; `wm` : greatest width in units, `W ≥ 2^50 width^2/8`, `dt ≥ 2^34 |Δ cos|`. -/
def axisChk (u L b : ℕ) (X : AxG) (wm W dt : ℕ) : Bool :=
  X.test && Nat.ble (Nat.mul (Nat.mul wm wm) 140737488355328) (Nat.mul W 10000000000000000000000) &&
  all9 (fun i => Nat.blt L (Nat.add b i) || bindN (X.n i) fun n => Nat.beq n (tickU u (Nat.add b i)) &&
    Nat.ble 51900000000 n && Nat.ble n 106230000000) &&
  all8 fun i => Nat.ble L (Nat.add b i) || (Nat.blt (X.n i) (X.n (Nat.succ i)) && Nat.ble (X.n (Nat.succ i)) (Nat.add (X.n i) wm) &&
    Nat.ble (Nat.mul 17179869184 (Nat.sub (X.t i) (X.t (Nat.succ i)))) (Nat.mul dt UN))

structure AxR (d : Data) (l B : ℕ) (X : AxG) (wm W dt : ℕ) : Prop where
  good : X.Good
  node : ∀ i, i<9 → 8*B+i ≤ 22*2^l → at9 d l B i = X.r i
  rng : ∀ i, i<9 → 8*B+i ≤ 22*2^l → 51900000000 ≤ X.n i ∧ X.n i ≤ 106230000000
  step : ∀ i, i<8 → 8*B+i < 22*2^l → X.n i < X.n (i+1) ∧ X.n (i+1) ≤ X.n i + wm
  dt : ∀ i, i<8 → 8*B+i < 22*2^l → (2^34:ℝ)*(X.t i-X.t (i+1)) ≤ dt*UU
  w : (wm:ℝ)^2*2^47 ≤ W*10^22

variable {d : Data} {l B : ℕ} {X Y : AxG} {wm W dt wm' W' dt' : ℕ}

theorem axisChk_ok (K : Knots d) (h : axisChk (2^l) (22*2^l) (8*B) X wm W dt = true) : AxR d l B X wm W dt := by
  simp only [axisChk,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have n (i : ℕ) (hi : i<9) (q : 8*B+i ≤ 22*2^l) := all9_ok h3 i hi
  have s (i : ℕ) (hi : i<8) (q : 8*B+i < 22*2^l) := all8_ok h4 i hi
  simp only [Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,bindN_eq,Bool.and_eq_true,Nat.beq_eq] at n s
  refine ⟨AxG.test_ok h1,fun i hi q => ?_,fun i hi q => ?_,fun i hi q => ?_,fun i hi q => ?_,?_⟩
  · have := ((n i hi q).resolve_left (not_lt.mpr q)).1.1
    unfold at9 AxG.r
    rw [pos_tick K q,this]
    rfl
  · have := (n i hi q).resolve_left (not_lt.mpr q)
    exact ⟨this.1.2,this.2⟩
  · exact ((s i hi q).resolve_left (not_le.mpr q)).1
  · have k := ((s i hi q).resolve_left (not_le.mpr q)).2
    have k' : ((17179869184*(X.t i-X.t (i+1)):ℕ):ℝ) ≤ ((dt*UN:ℕ):ℝ) := by exact_mod_cast k
    push_cast [UN_eq] at k'
    have m := monus_ge (X.t i) (X.t (i+1))
    change _ ≤ ((X.t i-X.t (i+1):ℕ):ℝ) at m
    linarith only [k',m]
  · have k' : ((wm*wm*140737488355328:ℕ):ℝ) ≤ ((W*10000000000000000000000:ℕ):ℝ) := by exact_mod_cast Nat.ble_eq.mp h2
    push_cast at k'
    linarith only [k']

theorem scale_eq : (scale:ℝ) = 10^11 := by unfold scale;norm_num

theorem AxR.val (h : AxR d l B X wm W dt) {i : ℕ} (hi : i<8) (q : 8*B+i < 22*2^l) : (axis d l B i).Valid := by
  have a := h.node i (by omega) q.le
  have b := h.node (i+1) (by omega) q
  have r := h.rng i (by omega) q.le
  have r' := h.rng (i+1) (by omega) q
  have s := (h.step i hi q).1
  refine ⟨?_,?_,?_⟩
  · change _ ≤ at9 d l B i
    rw [a];unfold AxG.r;rw [le_div_iff₀ scale_pos,scale_eq]
    have : ((51900000000:ℕ):ℝ) ≤ X.n i := by exact_mod_cast r.1
    push_cast at this;linarith only [this]
  · change at9 d l B i < at9 d l B (i+1)
    rw [a,b];unfold AxG.r
    exact div_lt_div_of_pos_right (by exact_mod_cast s) scale_pos
  · change at9 d l B (i+1) ≤ _
    rw [b];unfold AxG.r;rw [div_le_iff₀ scale_pos,scale_eq]
    have : (X.n (i+1):ℝ) ≤ ((106230000000:ℕ):ℝ) := by exact_mod_cast r'.2
    push_cast at this;linarith only [this]

theorem AxR.mono (h : AxR d l B X wm W dt) {i : ℕ} : ∀ {s : ℕ}, i+s ≤ 8 → 8*B+i+s ≤ 22*2^l → X.n i ≤ X.n (i+s)
  | 0,_,_ => le_rfl
  | s+1,a,b => (h.mono (s := s) (by omega) (by omega)).trans (h.step (i+s) (by omega) (by omega)).1.le

theorem AxR.width (h : AxR d l B X wm W dt) {i : ℕ} (hi : i<8) (q : 8*B+i < 22*2^l) :
    (X.r (i+1)-X.r i)^2/8 ≤ (W:ℝ)/2^50 := by
  have s := h.step i hi q
  have a : (X.n (i+1):ℝ)-X.n i ≤ wm := by have : (X.n (i+1):ℝ) ≤ ((X.n i+wm:ℕ):ℝ) := by exact_mod_cast s.2
                                          push_cast at this;linarith only [this]
  have b : 0 ≤ (X.n (i+1):ℝ)-X.n i := by have : (X.n i:ℝ) ≤ X.n (i+1) := by exact_mod_cast s.1.le
                                         linarith only [this]
  have c := pow_le_pow_left₀ b a 2
  have w := h.w
  unfold AxG.r
  rw [← sub_div,div_pow,scale_eq,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num at w ⊢
  linarith only [c,w]

/-! ## tiles -/
def Tile10.use (T : Tile10) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool := Tile10.rec (motive := fun _ => Bool) k T
theorem Tile10.use_eq (T : Tile10) (k) : T.use k = k T.i T.lo T.hi T.s T.r T.c1 T.ch T.cl := rfl

/-- `s` : number of cells of the tile; `T.s = 0` marks a tile that is not used -/
def tileChk (L b s : ℕ) (X : AxG) (T : Tile10) : Bool :=
  T.use fun i lo hi sq r c1 ch cl => Nat.beq sq 0 || (Nat.ble (Nat.add (Nat.add b i) s) L && Nat.ble (Nat.add i s) 8 && Nat.blt 0 s &&
    Nat.ble (Nat.mul lo UN) (Nat.mul QQ (X.t (Nat.add i s))) && Nat.ble (Nat.mul QQ (X.t i)) (Nat.mul hi UN) &&
    Nat.blt hi QQ && Nat.beq (Nat.add sq (Nat.mul lo lo)) 1099511627776 && Nat.beq (Nat.add r (Nat.mul hi hi)) 1099511627776 &&
    Nat.ble (Nat.mul (Nat.sub (Nat.mul 3 hi) QQ) 1152921504606846976) (Nat.mul c1 (Nat.mul (Nat.sub QQ hi) (Nat.mul (Nat.add QQ lo) (Nat.add QQ lo)))) &&
    Nat.ble 2199023255552 (Nat.mul ch (Nat.add QQ lo)) && Nat.ble (Nat.mul cl (Nat.add QQ hi)) 2199023255552)

def tileSeg (X : AxG) (i s : ℕ) : Segment := ⟨X.r i,X.r (i+s)⟩

theorem co_anti {x y : ℝ} (h : 0 ≤ x) (k : x ≤ y) : co y ≤ co x := by
  rw [co_def,co_def];nlinarith only [h,k]

theorem AxG.r_pos (X : AxG) (i : ℕ) : 0 ≤ X.r i := div_nonneg (nn _) scale_pos.le

theorem tileChk_ok (h : AxR d l B X wm W dt) {s : ℕ} {T : Tile10} (t : tileChk (22*2^l) (8*B) s X T = true) (p : 0 < T.s) :
    8*B+T.i+s ≤ 22*2^l ∧ T.i+s ≤ 8 ∧ T.OK (tileSeg X T.i s) := by
  simp only [tileChk,Tile10.use_eq,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,Nat.blt_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩ := t.resolve_left p.ne'
  change 8*B+T.i+s ≤ _ at h1
  change T.i+s ≤ 8 at h2
  have u0 := UU_pos
  have qp : (0:ℝ) < qr := by norm_num
  have l1 : (T.lo:ℝ) ≤ qr*co (X.r (T.i+s)) := by
    have k : ((T.lo*UN:ℕ):ℝ) ≤ ((QQ*X.t (T.i+s):ℕ):ℝ) := by exact_mod_cast h4
    push_cast [UN_eq,QQ_eq] at k
    rw [h.good.t _ (by omega)] at k
    refine le_of_mul_le_mul_right (a := UU) ?_ u0
    linarith only [k]
  have l2 : qr*co (X.r T.i) ≤ T.hi := by
    have k : ((QQ*X.t T.i:ℕ):ℝ) ≤ ((T.hi*UN:ℕ):ℝ) := by exact_mod_cast h5
    push_cast [UN_eq,QQ_eq] at k
    rw [h.good.t _ (by omega)] at k
    refine le_of_mul_le_mul_right (a := UU) ?_ u0
    linarith only [k]
  have hq : (T.hi:ℝ) < qr := by rw [← QQ_eq];exact_mod_cast h6
  have co' : ∀ x, (tileSeg X T.i s).inside x → Cos T.lo T.hi (co x) := fun x m =>
    ⟨l1.trans (mul_le_mul_of_nonneg_left (co_anti ((X.r_pos _).trans m.1) m.2) qp.le),
      (mul_le_mul_of_nonneg_left (co_anti (X.r_pos _) m.1) qp.le).trans l2,hq.le⟩
  have s1 : (T.s:ℝ)+T.lo*T.lo = qr^2 := by
    have : ((T.s+T.lo*T.lo:ℕ):ℝ) = ((1099511627776:ℕ):ℝ) := by exact_mod_cast h7
    push_cast at this;rw [this];norm_num
  have s2 : (T.r:ℝ)+T.hi*T.hi = qr^2 := by
    have : ((T.r+T.hi*T.hi:ℕ):ℝ) = ((1099511627776:ℕ):ℝ) := by exact_mod_cast h8
    push_cast at this;rw [this];norm_num
  refine ⟨h1,h2,⟨?_,?_,?_⟩,co',fun x m => ?_,fun x m => ?_,?_⟩
  · have r := (h.rng T.i (by omega) (by omega)).1
    change _ ≤ (X.n T.i:ℝ)/scale
    rw [le_div_iff₀ scale_pos,scale_eq]
    have : ((51900000000:ℕ):ℝ) ≤ X.n T.i := by exact_mod_cast r
    push_cast at this;linarith only [this]
  · have a := (h.step T.i (by omega) (by omega)).1
    have b := h.mono (i := T.i+1) (s := s-1) (by omega) (by omega)
    rw [show T.i+1+(s-1) = T.i+s by omega] at b
    exact div_lt_div_of_pos_right (by exact_mod_cast a.trans_le b) scale_pos
  · have r := (h.rng (T.i+s) (by omega) (by omega)).2
    change (X.n (T.i+s):ℝ)/scale ≤ _
    rw [div_le_iff₀ scale_pos,scale_eq]
    have : (X.n (T.i+s):ℝ) ≤ ((106230000000:ℕ):ℝ) := by exact_mod_cast r
    push_cast at this;linarith only [this]
  · have c := co' x m
    have := mul_le_mul c.l c.l (nn _) ((nn _).trans c.l)
    linarith only [this,s1]
  · have c := co' x m
    have := mul_le_mul c.h c.h ((nn _).trans c.l) (nn _)
    linarith only [this,s2]
  · refine ⟨?_,?_,?_,hq⟩
    · have k : ((Nat.sub (3*T.hi) QQ*1152921504606846976:ℕ):ℝ) ≤ ((T.c1*(Nat.sub QQ T.hi*((QQ+T.lo)*(QQ+T.lo))):ℕ):ℝ) := by exact_mod_cast h9
      have m := monus_ge (3*T.hi) QQ
      have e : ((Nat.sub QQ T.hi:ℕ):ℝ) = qr-T.hi := by
        change ((QQ-T.hi:ℕ):ℝ) = _
        rw [Nat.cast_sub h6.le,QQ_eq]
      push_cast [QQ_eq] at k m
      rw [e] at k
      have := mul_le_mul_of_nonneg_right m (show (0:ℝ) ≤ qr^3 by positivity)
      have e3 : qr^3 = 1152921504606846976 := by norm_num
      rw [e3] at this ⊢
      linarith only [this,k]
    · have k : ((2199023255552:ℕ):ℝ) ≤ ((T.ch*(QQ+T.lo):ℕ):ℝ) := by exact_mod_cast h10
      push_cast [QQ_eq] at k
      norm_num at k ⊢;linarith only [k]
    · have k : ((T.cl*(QQ+T.hi):ℕ):ℝ) ≤ ((2199023255552:ℕ):ℝ) := by exact_mod_cast h11
      push_cast [QQ_eq] at k
      norm_num at k ⊢;linarith only [k]

theorem inTile (h : AxR d l B X wm W dt) {i s c : ℕ} (a : i ≤ c) (b : c < i+s) (e : i+s ≤ 8) (f : 8*B+i+s ≤ 22*2^l) :
    InTile X.r c (tileSeg X i s) W := by
  have r := h.step c (by omega) (by omega)
  refine ⟨div_lt_div_of_pos_right (by exact_mod_cast r.1) scale_pos,?_,?_,h.width (by omega) (by omega)⟩
  · have m := h.mono (i := i) (s := c-i) (by omega) (by omega)
    rw [show i+(c-i) = c by omega] at m
    exact div_le_div_of_nonneg_right (by exact_mod_cast m) scale_pos.le
  · have m := h.mono (i := c+1) (s := i+s-(c+1)) (by omega) (by omega)
    rw [show c+1+(i+s-(c+1)) = i+s by omega] at m
    exact div_le_div_of_nonneg_right (by exact_mod_cast m) scale_pos.le

end
end T31.Node
