module
public import T31.GeoAngle10
@[expose] public section
/-! # The nodes of a universal block
`AxG` holds, for the nine nodes of one axis, the length `n` (units of `10^-11`), `t = U - n^2` (so that `t/U` is the
cosine), `s = U^2 - t^2` and `p = t U`. `nodesChk` tests four tables at all 729 nodes. -/
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face CaseGeometry
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option linter.all false

structure AxG where
  (n0 n1 n2 n3 n4 n5 n6 n7 n8 t0 t1 t2 t3 t4 t5 t6 t7 t8 s0 s1 s2 s3 s4 s5 s6 s7 s8 p0 p1 p2 p3 p4 p5 p6 p7 p8 : ℕ)

def pick9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 i : ℕ) : ℕ :=
  match i with
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7 | _ => a8
def AxG.n (x : AxG) : ℕ → ℕ := pick9 x.n0 x.n1 x.n2 x.n3 x.n4 x.n5 x.n6 x.n7 x.n8
def AxG.t (x : AxG) : ℕ → ℕ := pick9 x.t0 x.t1 x.t2 x.t3 x.t4 x.t5 x.t6 x.t7 x.t8
def AxG.s (x : AxG) : ℕ → ℕ := pick9 x.s0 x.s1 x.s2 x.s3 x.s4 x.s5 x.s6 x.s7 x.s8
def AxG.p (x : AxG) : ℕ → ℕ := pick9 x.p0 x.p1 x.p2 x.p3 x.p4 x.p5 x.p6 x.p7 x.p8

/-- `f i t s p` at the nine nodes -/
def AxG.all (x : AxG) (f : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  AxG.rec (motive := fun _ => Bool) (fun n0 n1 n2 n3 n4 n5 n6 n7 n8 t0 t1 t2 t3 t4 t5 t6 t7 t8 s0 s1 s2 s3 s4 s5 s6 s7 s8 p0 p1 p2 p3 p4 p5 p6 p7 p8 =>
    f 0 t0 s0 p0 && f 1 t1 s1 p1 && f 2 t2 s2 p2 && f 3 t3 s3 p3 && f 4 t4 s4 p4 && f 5 t5 s5 p5 && f 6 t6 s6 p6 && f 7 t7 s7 p7 && f 8 t8 s8 p8) x

theorem AxG.all_ok {x : AxG} {f : ℕ → ℕ → ℕ → ℕ → Bool} (h : x.all f = true) :
    ∀ i, i < 9 → f i (x.t i) (x.s i) (x.p i) = true := by
  obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,t0,t1,t2,t3,t4,t5,t6,t7,t8,s0,s1,s2,s3,s4,s5,s6,s7,s8,p0,p1,p2,p3,p4,p5,p6,p7,p8⟩ := x
  change (f 0 t0 s0 p0 && f 1 t1 s1 p1 && f 2 t2 s2 p2 && f 3 t3 s3 p3 && f 4 t4 s4 p4 && f 5 t5 s5 p5 && f 6 t6 s6 p6 && f 7 t7 s7 p7 && f 8 t8 s8 p8) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  intro i hi
  interval_cases i
  exacts [h0,h1,h2,h3,h4,h5,h6,h7,h8]

def UN : ℕ := 20000000000000000000000
def UN2 : ℕ := 400000000000000000000000000000000000000000000
theorem UN_eq : (UN:ℝ) = UU := by unfold UN UU;norm_num
theorem UN2_eq : UN2 = UN^2 := by unfold UN2 UN;norm_num

/-- the length of node `i` -/
def AxG.r (x : AxG) (i : ℕ) : ℝ := (x.n i:ℝ)/scale

structure AxG.Good (x : AxG) : Prop where
  t : ∀ i, i<9 → (x.t i:ℝ) = co (x.r i)*UU
  s : ∀ i, i<9 → (x.s i:ℝ) = (1-co (x.r i)^2)*UU^2
  p : ∀ i, i<9 → (x.p i:ℝ) = co (x.r i)*UU^2
  sq : ∀ i, i<9 → co (x.r i)^2 < 1

/-- one node: `nn = n^2` -/
def axTest (n t s p : ℕ) : Bool := Nat.beq (Nat.add t (Nat.mul n n)) UN && Nat.beq (Nat.add s (Nat.mul t t)) UN2 &&
  Nat.beq (Nat.mul t UN) p && Nat.blt 0 n && Nat.ble n 141421356237

theorem axTest_ok {n t s p : ℕ} (h : axTest n t s p = true) :
    (t:ℝ) = co ((n:ℝ)/scale)*UU ∧ (s:ℝ) = (1-co ((n:ℝ)/scale)^2)*UU^2 ∧ (p:ℝ) = co ((n:ℝ)/scale)*UU^2 ∧
      co ((n:ℝ)/scale)^2 < 1 := by
  simp only [axTest,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
  have a' : (t:ℝ)+(n:ℝ)*n = UU := by rw [← UN_eq,← a];push_cast [Nat.add_eq,Nat.mul_eq];ring
  have b' : (s:ℝ)+(t:ℝ)*t = UU^2 := by
    rw [← UN_eq,← Nat.cast_pow,← UN2_eq,← b];push_cast [Nat.add_eq,Nat.mul_eq];ring
  have c' : (t:ℝ)*UU = p := by rw [← UN_eq,← c];push_cast [Nat.mul_eq];ring
  have U : UU = 2*scale^2 := by unfold UU scale;norm_num
  have u0 := UU_pos
  have k : co ((n:ℝ)/scale)*UU = t := by
    have v : ((n:ℝ)/scale)^2/2*(2*scale^2) = n*n := by
      have := scale_pos.ne'
      field_simp
    rw [co_def,sub_mul,one_mul]
    nth_rewrite 2 [U]
    rw [v]
    linarith only [a']
  have dn : (0:ℝ) < n := by exact_mod_cast d
  have en : (n:ℝ) ≤ 141421356237 := by exact_mod_cast e
  refine ⟨k.symm,?_,?_,?_⟩
  · linear_combination b' + (t + co ((n:ℝ)/scale)*UU)*k
  · linear_combination -c' - UU*k
  · have t0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
    have t1 : (t:ℝ) < UU := by nlinarith only [a',dn]
    have : (co ((n:ℝ)/scale)*UU)^2 < UU^2 := by rw [k];nlinarith only [t0,t1]
    rw [mul_pow] at this
    have := lt_of_mul_lt_mul_right (this.trans_eq (one_mul _).symm) (by positivity)
    exact this

def AxG.test (x : AxG) : Bool :=
  axTest x.n0 x.t0 x.s0 x.p0 && axTest x.n1 x.t1 x.s1 x.p1 && axTest x.n2 x.t2 x.s2 x.p2 && axTest x.n3 x.t3 x.s3 x.p3 && axTest x.n4 x.t4 x.s4 x.p4 && axTest x.n5 x.t5 x.s5 x.p5 && axTest x.n6 x.t6 x.s6 x.p6 && axTest x.n7 x.t7 x.s7 x.p7 && axTest x.n8 x.t8 x.s8 x.p8

theorem AxG.test_ok {x : AxG} (h : x.test = true) : x.Good := by
  have k : ∀ i, i<9 → axTest (x.n i) (x.t i) (x.s i) (x.p i) = true := by
    simp only [AxG.test,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
    intro i hi
    interval_cases i
    exacts [h0,h1,h2,h3,h4,h5,h6,h7,h8]
  exact ⟨fun i hi => (axTest_ok (k i hi)).1,fun i hi => (axTest_ok (k i hi)).2.1,
    fun i hi => (axTest_ok (k i hi)).2.2.1,fun i hi => (axTest_ok (k i hi)).2.2.2⟩

/-- lane `k` of 64 bits -/
def g64 (x k : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (Nat.mul 64 k)) 18446744073709551616

theorem g64_eq (x k : ℕ) : g64 x k = get 64 x k := by
  rw [show g64 x k = (x >>> (64*k)) % 2^64 from rfl,← get0,get_sr,zero_add]
theorem g64_row (T i j k : ℕ) : g64 (Nat.shiftRight (Nat.shiftRight T (Nat.mul 5184 i)) (Nat.mul 576 j)) k =
    get 64 T (81*i+9*j+k) := by
  rw [← g64_eq]
  unfold g64
  congr 1
  change ((T >>> (5184*i)) >>> (576*j)) >>> (64*k) = T >>> (64*(81*i+9*j+k))
  rw [← Nat.shiftRight_add,← Nat.shiftRight_add]
  congr 1
  ring

def nodeTest (sx px ty sy py tx tz sz pz xy sxy a b c d : ℕ) : Bool :=
  bindN (Nat.mul ty tz) fun Q => bindN (Nat.mul sy sz) fun S => bindN (Nat.mul tx tz) fun Q' =>
  bindN a fun a => bindN b fun b => bindN c fun c => bindN d fun d =>
  detChk d (Nat.add (Nat.sub px Q) (Nat.sub Q px)) S && angChk a px Q S && angChk b py Q' (Nat.mul sx sz) && angChk c pz xy sxy

def nodesChk (X Y Z : AxG) (T1 T2 T3 T4 : ℕ) : Bool :=
  X.all fun i tx sx px =>
  bindN (Nat.shiftRight T1 (Nat.mul 5184 i)) fun A1 => bindN (Nat.shiftRight T2 (Nat.mul 5184 i)) fun A2 =>
  bindN (Nat.shiftRight T3 (Nat.mul 5184 i)) fun A3 => bindN (Nat.shiftRight T4 (Nat.mul 5184 i)) fun A4 =>
  Y.all fun j ty sy py => bindN (Nat.mul tx ty) fun xy => bindN (Nat.mul sx sy) fun sxy =>
  bindN (Nat.shiftRight A1 (Nat.mul 576 j)) fun B1 => bindN (Nat.shiftRight A2 (Nat.mul 576 j)) fun B2 =>
  bindN (Nat.shiftRight A3 (Nat.mul 576 j)) fun B3 => bindN (Nat.shiftRight A4 (Nat.mul 576 j)) fun B4 =>
  Z.all fun k tz sz pz => nodeTest sx px ty sy py tx tz sz pz xy sxy (g64 B1 k) (g64 B2 k) (g64 B3 k) (g64 B4 k)

def f34 (a : ℕ) : ℝ := (a:ℝ)/2^34

/-- the four tables at one node -/
structure NodeOK (x y z : ℝ) (a b c d : ℕ) : Prop where
  a : f34 a ≤ (angOwn y z).v x
  b : f34 b ≤ (angOwn z x).v y
  c : f34 c ≤ (angOwn x y).v z
  dl : f34 d ≤ detR x y z
  dh : detR x y z ≤ f34 (d+1)

theorem nodesChk_ok {X Y Z : AxG} {T1 T2 T3 T4 : ℕ} (gx : X.Good) (gy : Y.Good) (gz : Z.Good)
    (h : nodesChk X Y Z T1 T2 T3 T4 = true) : ∀ i j k, i<9 → j<9 → k<9 →
    NodeOK (X.r i) (Y.r j) (Z.r k) (get 64 T1 (81*i+9*j+k)) (get 64 T2 (81*i+9*j+k)) (get 64 T3 (81*i+9*j+k))
      (get 64 T4 (81*i+9*j+k)) := by
  intro i j k hi hj hk
  have h := AxG.all_ok h i hi
  try dsimp only at h
  rw [bindN_eq,bindN_eq,bindN_eq,bindN_eq] at h
  have h := AxG.all_ok h j hj
  try dsimp only at h
  rw [bindN_eq,bindN_eq,bindN_eq,bindN_eq,bindN_eq,bindN_eq] at h
  have h := AxG.all_ok h k hk
  dsimp only [nodeTest] at h
  rw [bindN_eq,bindN_eq,bindN_eq,bindN_eq,bindN_eq,bindN_eq,bindN_eq,g64_row,g64_row,g64_row,g64_row,
    Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨⟨h4,h1⟩,h2⟩,h3⟩ := h
  have mul (a b : ℕ) : ((Nat.mul a b : ℕ):ℝ) = a*b := Nat.cast_mul ..
  have u0 := UU_pos
  have x1 := gx.sq i hi
  have y1 := gy.sq j hj
  have z1 := gz.sq k hk
  have hx := gx.t i hi;have hy := gy.t j hj;have hz := gz.t k hk
  have sx := gx.s i hi;have sy := gy.s j hj;have sz := gz.s k hk
  have d := detTest_ok (r := X.r i) (y := Y.r j) (z := Z.r k) u0 U4_eq (gx.p i hi)
    (by rw [mul,hy,hz];ring) (by rw [mul,sy,sz];ring) h4
  have a := angChk_ok (x := co (X.r i)) (y := co (Y.r j)) (z := co (Z.r k)) u0 y1 z1 (gx.p i hi)
    (by rw [mul,hy,hz];ring) (by rw [mul,sy,sz];ring) h1
  have b := angChk_ok (x := co (Y.r j)) (y := co (Z.r k)) (z := co (X.r i)) u0 z1 x1 (gy.p j hj)
    (by rw [mul,hx,hz];ring) (by rw [mul,sx,sz];ring) h2
  have c := angChk_ok (x := co (Z.r k)) (y := co (X.r i)) (z := co (Y.r j)) u0 x1 y1 (gz.p k hk)
    (by rw [mul,hx,hy];ring) (by rw [mul,sx,sy];ring) h3
  exact ⟨a,b,c,d.1,by unfold f34;push_cast;exact d.2⟩

end
end T31.Node
