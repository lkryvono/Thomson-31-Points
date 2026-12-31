module
public import T31.GeoAxis10
@[expose] public section
/-! # Heights at the nodes, dead cells, and masks bounded by one-axis tests -/
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face CaseGeometry
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option linter.all false

variable {d : Data} {l B0 B1 B2 : ℕ} {X Y Z : AxG} {w0 V0 t0 w1 V1 t1 w2 V2 t2 : ℕ}

/-- `a b c` : squared lengths in units; `e ≥ 2^40 (1+H)` -/
def hNode (ab sab c e : ℕ) : Bool :=
  bindN (Nat.add (Nat.sub sab c) (Nat.sub c sab)) fun d =>
  Nat.ble (Nat.mul 1099511627776 (Nat.sub (Nat.add 1000000000000000000000000000000000000000000000000000000000000000000000000
      (Nat.mul 2859750000000000000000000000 (Nat.sub (Nat.mul 4 ab) (Nat.mul d d)))) (Nat.mul 1000000 (Nat.mul ab c))))
    (Nat.mul e 1000000000000000000000000000000000000000000000000000000000000000000000000)

def hChk (X Y Z : AxG) (E : ℕ) : Bool :=
  all9 fun i => bindN (Nat.mul (X.n i) (X.n i)) fun a => bindN (Nat.shiftRight E (Nat.mul 5184 i)) fun E1 =>
  all9 fun j => bindN (Nat.mul (Y.n j) (Y.n j)) fun b => bindN (Nat.mul a b) fun ab => bindN (Nat.add a b) fun sab =>
  bindN (Nat.shiftRight E1 (Nat.mul 576 j)) fun E2 =>
  all9 fun k => bindN (Nat.mul (Z.n k) (Z.n k)) fun c => bindN (g64 E2 k) fun e => hNode ab sab c e

theorem hNode_ok {x y z e : ℕ} (h : hNode (x*x*(y*y)) (x*x+y*y) (z*z) e = true) :
    1 + H ((x:ℝ)/scale) ((y:ℝ)/scale) ((z:ℝ)/scale) ≤ (e:ℝ)/2^40 := by
  unfold hNode at h
  rw [bindN_eq,Nat.ble_eq] at h
  have dd : (((Nat.add (Nat.sub (x*x+y*y) (z*z)) (Nat.sub (z*z) (x*x+y*y)):ℕ):ℝ))^2 = ((x:ℝ)*x+y*y-z*z)^2 := by
    change (((x*x+y*y-z*z)+(z*z-(x*x+y*y)):ℕ):ℝ)^2 = _
    rcases le_total (x*x+y*y) (z*z) with u|u
    · rw [Nat.sub_eq_zero_of_le u,zero_add,Nat.cast_sub u];push_cast;ring
    · rw [Nat.sub_eq_zero_of_le u,add_zero,Nat.cast_sub u];push_cast;ring
  generalize Nat.add (Nat.sub (x*x+y*y) (z*z)) (Nat.sub (z*z) (x*x+y*y)) = q at *
  have m1 := monus_ge (Nat.mul 4 (x*x*(y*y))) (Nat.mul q q)
  generalize Nat.sub (Nat.mul 4 (x*x*(y*y))) (Nat.mul q q) = F at *
  have m2 := monus_ge (Nat.add 1000000000000000000000000000000000000000000000000000000000000000000000000
    (Nat.mul 2859750000000000000000000000 F)) (Nat.mul 1000000 (Nat.mul (x*x*(y*y)) (z*z)))
  generalize Nat.sub (Nat.add 1000000000000000000000000000000000000000000000000000000000000000000000000
    (Nat.mul 2859750000000000000000000000 F)) (Nat.mul 1000000 (Nat.mul (x*x*(y*y)) (z*z))) = G at *
  have h' : ((Nat.mul 1099511627776 G:ℕ):ℝ) ≤ ((Nat.mul e 1000000000000000000000000000000000000000000000000000000000000000000000000:ℕ):ℝ) := by
    exact_mod_cast h
  push_cast [Nat.mul_eq,Nat.add_eq] at m1 m2 h'
  have s : (scale:ℝ) = 100000000000 := by rw [scale_eq];norm_num
  unfold H
  rw [s,show 1 + (285975/1000000 * (2*(((x:ℝ)/100000000000)^2*((y:ℝ)/100000000000)^2+((y:ℝ)/100000000000)^2*((z:ℝ)/100000000000)^2+((z:ℝ)/100000000000)^2*((x:ℝ)/100000000000)^2) -
      (((x:ℝ)/100000000000)^2)^2 - (((y:ℝ)/100000000000)^2)^2 - (((z:ℝ)/100000000000)^2)^2) -
      ((x:ℝ)/100000000000)^2*((y:ℝ)/100000000000)^2*((z:ℝ)/100000000000)^2) =
    (1000000000000000000000000000000000000000000000000000000000000000000000000 +
      2859750000000000000000000000*(4*((x:ℝ)*x*(y*y)) - ((x:ℝ)*x+y*y-z*z)^2) - 1000000*((x:ℝ)*x*(y*y)*(z*z))) /
      1000000000000000000000000000000000000000000000000000000000000000000000000 by ring,
    div_le_div_iff₀ (by norm_num) (by norm_num)]
  rw [← dd]
  norm_num
  linarith only [m1,m2,h']

theorem hChk_ok {E : ℕ} (h : hChk X Y Z E = true) {i j k : ℕ} (hi : i<9) (hj : j<9) (hk : k<9) :
    1 + H (X.r i) (Y.r j) (Z.r k) ≤ (get 64 E (81*i+9*j+k):ℝ)/2^40 := by
  unfold hChk at h
  have h := all9_ok h i hi
  try dsimp only at h
  rw [bindN_eq,bindN_eq] at h
  have h := all9_ok h j hj
  try dsimp only at h
  rw [bindN_eq,bindN_eq,bindN_eq,bindN_eq] at h
  have h := all9_ok h k hk
  try dsimp only at h
  rw [bindN_eq,bindN_eq,g64_row] at h
  exact hNode_ok h

/-! ## masks -/
def MI : ℕ := 2417851639229258349412351
def MJ : ℕ := 596840231834865089721763751618623592684609347819931742823928799725429869070133985941399508202789793760055943346163937350454237958901182625179757015202772324519818618378629034068536457750254882652671
def MK : ℕ := 5526446103147196667219391080635279576030046794230093003294328631825232544738157534062375579247025434385318719174724063753665942986063387373046092149680912145657135208381049159633330865934840563060190527355840568230401
theorem MI_bit : ∀ j k, j<9 → k<9 → MI.testBit (9*j+k) = true := by
  have h : ∀ j<9, ∀ k<9, MI.testBit (9*j+k) = true := by decide +kernel
  exact fun j k a b => h j a k b
theorem MJ_bit : ∀ j k, j<9 → k<9 → MJ.testBit (81*j+k) = true := by
  have h : ∀ j<9, ∀ k<9, MJ.testBit (81*j+k) = true := by decide +kernel
  exact fun j k a b => h j a k b
theorem MK_bit : ∀ j k, j<9 → k<9 → MK.testBit (81*j+9*k) = true := by
  have h : ∀ j<9, ∀ k<9, MK.testBit (81*j+9*k) = true := by decide +kernel
  exact fun j k a b => h j a k b

/-- every cell of the mask passes the three one-axis tests -/
def sliceChk (m : ℕ) (p q r : ℕ → Bool) : Bool :=
  Nat.beq m 0 || (all8 (fun i => Nat.beq (Nat.land (Nat.shiftRight m (Nat.mul 81 i)) MI) 0 || p i) &&
  all8 (fun j => Nat.beq (Nat.land (Nat.shiftRight m (Nat.mul 9 j)) MJ) 0 || q j) &&
  all8 fun k => Nat.beq (Nat.land (Nat.shiftRight m k) MK) 0 || r k)

theorem land_ne {m M s n : ℕ} (h : m.testBit (s+n) = true) (k : M.testBit n = true) :
    Nat.land (Nat.shiftRight m s) M ≠ 0 := by
  intro z
  have := congrArg (fun t : ℕ => t.testBit n) z
  change ((m >>> s) &&& M).testBit n = Nat.testBit 0 n at this
  rw [Nat.testBit_and,Nat.testBit_shiftRight,h,k,Nat.zero_testBit] at this
  exact absurd this (by decide)

theorem sliceChk_ok {m : ℕ} {p q r : ℕ → Bool} (h : sliceChk m p q r = true) {i j k : ℕ} (hi : i<8) (hj : j<8) (hk : k<8)
    (b : bit m i j k) : p i = true ∧ q j = true ∧ r k = true := by
  unfold bit at b
  simp only [sliceChk,Bool.or_eq_true,Bool.and_eq_true] at h
  have m0 : ¬ Nat.beq m 0 = true := by
    intro z
    rw [Nat.eq_of_beq_eq_true z,Nat.zero_testBit] at b
    exact absurd b (by decide)
  obtain ⟨⟨a,b'⟩,c⟩ := h.resolve_left m0
  have a := all8_ok a i hi
  have b' := all8_ok b' j hj
  have c := all8_ok c k hk
  simp only [Bool.or_eq_true,Nat.beq_eq] at a b' c
  refine ⟨a.resolve_left (land_ne (n := 9*j+k) ?_ (MI_bit j k (by omega) (by omega))),
    b'.resolve_left (land_ne (n := 81*i+k) ?_ (MJ_bit i k (by omega) (by omega))),
    c.resolve_left (land_ne (n := 81*i+9*j) ?_ (MK_bit i j (by omega) (by omega)))⟩
  · rw [← b];congr 1;change 81*i+_ = _;omega
  · rw [← b];congr 1;change 9*j+_ = _;omega
  · rw [← b];congr 1;omega

theorem const729 (c : ℕ) : Nat.mul c Node10.o729 = pack 64 729 (fun _ => c) := by
  have r : Node10.o729 = rep 64 729 := by decide +kernel
  change c*Node10.o729 = _
  rw [r,mul_comm,rep_mul (by decide)]

/-! ## dead cells -/
def thinOK (L b : ℕ) (X : AxG) (i : ℕ) : Bool := Nat.blt (Nat.add b i) L &&
  Nat.ble (Nat.mul (X.n (Nat.succ i)) (X.n (Nat.succ i))) (Nat.add (Nat.mul (X.n i) (X.n i)) 1690000000000000000000)
def farOK (L b : ℕ) (X : AxG) (i : ℕ) : Bool := Nat.blt (Nat.add b i) L && Nat.blt 85000000000 (X.n i)

def deadChk (L b0 b1 b2 : ℕ) (X Y Z : AxG) (E z zH zF : ℕ) : Bool :=
  Nat.beq z (Nat.lor zH zF) && sliceChk zH (thinOK L b0 X) (thinOK L b1 Y) (thinOK L b2 Z) &&
  sliceChk zF (farOK L b0 X) (farOK L b1 Y) (farOK L b2 Z) &&
  pass9 zH (Nat.sub (Nat.mul 9223373136366403583 Node10.o729) E)

theorem AxR.thin (h : AxR d l B0 X w0 V0 t0) {i : ℕ} (hi : i<8) (t : thinOK (22*2^l) (8*B0) X i = true) :
    (axis d l B0 i).Thin := by
  simp only [thinOK,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at t
  have q : 8*B0+i < 22*2^l := t.1
  refine ⟨h.val hi q,?_⟩
  change (at9 d l B0 (i+1))^2 - (at9 d l B0 i)^2 ≤ _
  rw [h.node i (by omega) q.le,h.node (i+1) (by omega) q]
  have k : ((X.n (i+1)*X.n (i+1):ℕ):ℝ) ≤ ((X.n i*X.n i+1690000000000000000000:ℕ):ℝ) := by exact_mod_cast t.2
  push_cast at k
  unfold AxG.r
  rw [div_pow,div_pow,← sub_div,div_le_iff₀ (by have := scale_pos;positivity),scale_eq]
  norm_num
  linarith only [k]

theorem AxR.far (h : AxR d l B0 X w0 V0 t0) {i : ℕ} (hi : i<8) (t : farOK (22*2^l) (8*B0) X i = true) :
    0.850 < (axis d l B0 i).lo := by
  simp only [farOK,Bool.and_eq_true,Nat.blt_eq] at t
  have q : 8*B0+i < 22*2^l := t.1
  change _ < at9 d l B0 i
  rw [h.node i (by omega) q.le]
  have k : ((85000000000:ℕ):ℝ) < X.n i := by exact_mod_cast t.2
  push_cast at k
  unfold AxG.r
  rw [lt_div_iff₀ scale_pos,scale_eq,show (0.850:ℝ)*10^11 = 85000000000 by norm_num]
  exact k

theorem top_get {x n : ℕ} (h : x.testBit (64*n+63) = true) : 2^63 ≤ get 64 x n := by
  apply Nat.ge_two_pow_of_testBit
  have e : get 64 x n = (x >>> (64*n)) % 2^64 := (g64_eq x n).symm
  rw [e,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,h]
  decide

theorem at_ends {I i : ℕ} {x : ℝ} (h : (axis d l I i).ends x) : ∃ a, a<2 ∧ x = at9 d l I (i+a) := ends9 h

theorem deadChk_ok (hx : AxR d l B0 X w0 V0 t0) (hy : AxR d l B1 Y w1 V1 t1) (hz : AxR d l B2 Z w2 V2 t2) {E z zH zF : ℕ}
    (hE : P9 E 41 (get 64 E)) (hh : hChk X Y Z E = true)
    (h : deadChk (22*2^l) (8*B0) (8*B1) (8*B2) X Y Z E z zH zF = true) : AxisBits d ⟨l,B0,B1,B2⟩ z Dead := by
  simp only [deadChk,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  intro i j k hi hj hk b
  have e : z = zH ||| zF := Nat.eq_of_beq_eq_true h1
  unfold bit at b
  rw [e,Nat.testBit_or,Bool.or_eq_true] at b
  rcases b with b|b
  · obtain ⟨p,q,r⟩ := sliceChk_ok h2 hi hj hk b
    refine .inr ⟨hx.thin hi p,hy.thin hj q,hz.thin hk r,fun x y z ex ey ez => ?_⟩
    obtain ⟨a,ha,rfl⟩ := at_ends ex
    obtain ⟨b',hb,rfl⟩ := at_ends ey
    obtain ⟨c,hc,rfl⟩ := at_ends ez
    simp only [thinOK,Bool.and_eq_true,Nat.blt_eq] at p q r
    have p := p.1;have q := q.1;have r := r.1
    change 8*B0+i < _ at p
    change 8*B1+j < _ at q
    change 8*B2+k < _ at r
    rw [hx.node (i+a) (by omega) (by omega),hy.node (j+b') (by omega) (by omega),hz.node (k+c) (by omega) (by omega)]
    have t := pass9_ok h4 hi hj hk b ha hb hc
    have g := top_get t
    have n : 81*(i+a)+9*(j+b')+(k+c) < 729 := by omega
    have s : Nat.sub (Nat.mul 9223373136366403583 Node10.o729) E =
        pack 64 729 (fun n => 9223373136366403583 - get 64 E n) := by
      have o := const729 9223373136366403583
      have u := hE.1
      rw [o]
      nth_rewrite 1 [u]
      exact pack_sub fun n hn => ((hE.2 n hn).le.trans (by norm_num))
    rw [s,get_pack (fun n _ => lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)) _ n] at g
    have g' : get 64 E (81*(i+a)+9*(j+b')+(k+c)) < 2^40 := by omega
    have H' := hChk_ok hh (i := i+a) (j := j+b') (k := k+c) (by omega) (by omega) (by omega)
    have : (get 64 E (81*(i+a)+9*(j+b')+(k+c)):ℝ) < 2^40 := by exact_mod_cast g'
    have : (get 64 E (81*(i+a)+9*(j+b')+(k+c)):ℝ)/2^40 < 1 := by rw [div_lt_one (by positivity)];exact this
    linarith only [H',this]
  · obtain ⟨p,q,r⟩ := sliceChk_ok h3 hi hj hk b
    exact .inl ⟨hx.far hi p,hy.far hj q,hz.far hk r⟩

/-! ## the word for beta -/
/-- `e` : heights with the fee, at scale `2^40` -/
def betaChk (L b0 b1 b2 w0 w1 w2 E ok e pen : ℕ) : Bool :=
  included9 e (Nat.mul Node10.o729 (Nat.pred (Nat.pow 2 41))) && ge729 e (Nat.add E (Nat.mul pen Node10.o729)) &&
  Nat.blt pen 1099511627776 &&
  Nat.ble (Nat.mul 1099511627776 (Nat.add (Nat.add (Nat.mul w0 w0) (Nat.mul w1 w1)) (Nat.mul w2 w2)))
    (Nat.mul pen 20000000000000000000000) &&
  sliceChk ok (fun i => Nat.blt (Nat.add b0 i) L) (fun i => Nat.blt (Nat.add b1 i) L) (fun i => Nat.blt (Nat.add b2 i) L)

theorem AxR.pen (h : AxR d l B0 X w0 V0 t0) {i : ℕ} (hi : i<8) (q : 8*B0+i < 22*2^l) :
    (axis d l B0 i).pen ≤ (w0:ℝ)^2/10^22/2 := by
  unfold Segment.pen
  change (at9 d l B0 (i+1) - at9 d l B0 i)^2/2 ≤ _
  rw [h.node i (by omega) q.le,h.node (i+1) (by omega) q]
  have s := h.step i hi q
  have a : (X.n (i+1):ℝ)-X.n i ≤ w0 := by have : (X.n (i+1):ℝ) ≤ ((X.n i+w0:ℕ):ℝ) := by exact_mod_cast s.2
                                          push_cast at this;linarith only [this]
  have b : 0 ≤ (X.n (i+1):ℝ)-X.n i := by have : (X.n i:ℝ) ≤ X.n (i+1) := by exact_mod_cast s.1.le
                                         linarith only [this]
  have c := pow_le_pow_left₀ b a 2
  unfold AxG.r
  rw [← sub_div,div_pow,scale_eq]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  norm_num
  exact div_le_div_of_nonneg_right c (by norm_num)

theorem betaChk_ok (hx : AxR d l B0 X w0 V0 t0) (hy : AxR d l B1 Y w1 V1 t1) (hz : AxR d l B2 Z w2 V2 t2) {E ok e pen : ℕ}
    (hE : P9 E 41 (get 64 E)) (hh : hChk X Y Z E = true)
    (h : betaChk (22*2^l) (8*B0) (8*B1) (8*B2) w0 w1 w2 E ok e pen = true) :
    Heights10 e ∧ AtMask ok (CheckHeight d ⟨l,B0,B1,B2⟩ (65536*e)) := by
  simp only [betaChk,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  have he := p9_mask (by decide) h1
  have c := cube_get (he.tight (by decide))
  refine ⟨⟨_,c,fun i j k hi hj hk => (he.2 _ (by omega)).le⟩,?_⟩
  intro i j k hi hj hk b x y z ux uy uz
  obtain ⟨p,q,r⟩ := sliceChk_ok h5 hi hj hk b
  rw [Nat.blt_eq] at p q r
  change 8*B0+i < _ at p
  change 8*B1+j < _ at q
  change 8*B2+k < _ at r
  have P : P9 (Nat.mul pen Node10.o729) 40 (fun _ => pen) := ⟨const729 pen,fun _ _ => by omega⟩
  have n : 81*(i+x)+9*(j+y)+(k+z) < 729 := by omega
  have g := ge729_ok (he.weak (by decide)) ((hE.add (P.weak (by decide))).weak (by decide)) h2 _ n
  have H' := hChk_ok hh (i := i+x) (j := j+y) (k := k+z) (by omega) (by omega) (by omega)
  dsimp only
  rw [hx.node (i+x) (by omega) (by omega),hy.node (j+y) (by omega) (by omega),hz.node (k+z) (by omega) (by omega)]
  have p0 := hx.pen hi p
  have p1 := hy.pen hj q
  have p2 := hz.pen hk r
  have en : entry9 (65536*e) (idx9 (i+x) (j+y) (k+z)) = 65536*get 64 e (81*(i+x)+9*(j+y)+(k+z)) := by
    have t : 65536*e = cube (fun i j k => 65536*get 64 e (81*i+9*j+k)) := by
      nth_rewrite 1 [c];exact cube_scale _ _
    rw [t]
    refine cube_at (f := fun i j k => 65536*get 64 e (81*i+9*j+k)) (fun i j k hi hj hk => ?_) (by omega) (by omega) (by omega)
    have := he.2 (81*i+9*j+k) (by omega)
    dsimp only;omega
  unfold over9
  rw [en]
  have g' : ((get 64 E (81*(i+x)+9*(j+y)+(k+z)) + pen:ℕ):ℝ) ≤ (get 64 e (81*(i+x)+9*(j+y)+(k+z)):ℝ) := by exact_mod_cast g
  have h4' : ((1099511627776*(w0*w0+w1*w1+w2*w2):ℕ):ℝ) ≤ ((pen*20000000000000000000000:ℕ):ℝ) := by exact_mod_cast h4
  push_cast at g' h4' ⊢
  generalize (get 64 E (81*(i+x)+9*(j+y)+(k+z)):ℝ) = u at *
  generalize (get 64 e (81*(i+x)+9*(j+y)+(k+z)):ℝ) = v at *
  norm_num at H' p0 p1 p2 h4' ⊢
  linarith only [H',p0,p1,p2,h4',g']

end
end T31.Node
