module
public import T31.NodeWidth10
@[expose] public section
namespace T31.Node
open T31.One Lane Node10
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 100000
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
set_option exponentiation.threshold 620

def NodeScalarCheck10A (u : Uni) (tl : ℕ) (d : Knot) (p : Pol) (row e : ℕ) (v : Base) : Prop :=
  let w := d.w0 *' u.a0 +' d.w1 *' u.a1
  let Sp := u.hr *' kr +' (p.sum *' kM +' kS) *' u.on +' K22 *' w
  let Sn := K22 *' (p.M1 *' u.p1 +' p.M2 *' u.p2 +' p.M3 *' u.p3 +' p.M4 *' u.p4 +' p.M5 *' u.p5 +' p.M6 *' u.p6 +' p.M7 *' u.p7 +' tl) +' (Node10.feeS (Node10.lane row 1 +' Node10.lane row 5 -' jU) e) *' u.on
  let B := K22 *' (d.B0 *' u.a0 +' d.B1 *' u.a1)
  let Boff := kB *' (u.a0 +' u.a1)
  v.sp *' kv +' Sn +' Boff +' p.sigP *' u.on ≤ Sp +' B ∧
  v.sm *' kv +' Sn +' B +' p.sigM *' u.on ≤ Sp +' Boff ∧
  w +' kW *' u.on ≤ v.wu *' kw ∧
  v.wr *' kw +' (Node10.feeW (Node10.lane row 0) e) *' u.on ≤ d.w0 *' u.v0 +' d.w1 *' u.v1 +' kR *' u.on

structure Inputs10A (u : Uni) (tl : ℕ) (d : Knot) (p : Pol) (row e : ℕ) (v : Base)
  (us : ℕ → Uni) (ts : ℕ → ℕ) (vs : ℕ → Base) : Prop where
  xdB0 : Cap10 d.B0 64
  xdB1 : Cap10 d.B1 64
  xdw0 : Cap10 d.w0 64
  xdw1 : Cap10 d.w1 64
  xpM1 : Cap10 p.M1 64
  xpM2 : Cap10 p.M2 64
  xpM3 : Cap10 p.M3 64
  xpM4 : Cap10 p.M4 64
  xpM5 : Cap10 p.M5 64
  xpM6 : Cap10 p.M6 64
  xpM7 : Cap10 p.M7 64
  xpsum : Cap10 p.sum 64
  xpsigP : Cap10 p.sigP 210
  xpsigM : Cap10 p.sigM 210
  xuon : Strided10 u.on (fun j => (us j).on) 80
  xua0 : Strided10 u.a0 (fun j => (us j).a0) 80
  xua1 : Strided10 u.a1 (fun j => (us j).a1) 80
  xuhr : Strided10 u.hr (fun j => (us j).hr) 80
  xup1 : Strided10 u.p1 (fun j => (us j).p1) 80
  xup2 : Strided10 u.p2 (fun j => (us j).p2) 80
  xup3 : Strided10 u.p3 (fun j => (us j).p3) 80
  xup4 : Strided10 u.p4 (fun j => (us j).p4) 80
  xup5 : Strided10 u.p5 (fun j => (us j).p5) 80
  xup6 : Strided10 u.p6 (fun j => (us j).p6) 80
  xup7 : Strided10 u.p7 (fun j => (us j).p7) 80
  xuv0 : Strided10 u.v0 (fun j => (us j).v0) 80
  xuv1 : Strided10 u.v1 (fun j => (us j).v1) 80
  xvsp : Strided10 v.sp (fun j => (vs j).sp) 64
  xvsm : Strided10 v.sm (fun j => (vs j).sm) 64
  xvwu : Strided10 v.wu (fun j => (vs j).wu) 64
  xvwr : Strided10 v.wr (fun j => (vs j).wr) 64
  xtl : Strided10 tl ts 144
  cS : Cap10 (Node10.feeS (Node10.lane row 1 +' Node10.lane row 5 -' jU) e) 224
  cW : Cap10 (Node10.feeW (Node10.lane row 0) e) 224

theorem unpack10A {u : Uni} {tl hh : ℕ} {d : Knot} {p : Pol} {row e : ℕ} {v : Base}
    {us : ℕ → Uni} {ts : ℕ → ℕ} {vs : ℕ → Base}
    (a : Inputs10A u tl d p row e v us ts vs)
    (ok : Node10.side1A u tl hh d p row e v = true)
    (i : ℕ) (hit : hh.testBit (576*i+575)=true) (lt : i<9) :
    NodeScalarCheck10A (us i) (ts i) d p row e (vs i) := by
  have prodw := (Strided10.plus (Strided10.scaleL a.xdw0 a.xua0) (Strided10.scaleL a.xdw1 a.xua1))
  have prodSp := (Strided10.plus (Strided10.plus (Strided10.scaleR a.xuhr (show Cap10 kr 111 by unfold Cap10; decide +kernel)) (Strided10.scaleL (Cap10.plus (Cap10.times a.xpsum (show Cap10 kM 135 by unfold Cap10; decide +kernel)) (show Cap10 kS 178 by unfold Cap10; decide +kernel)) a.xuon)) (Strided10.scaleL (show Cap10 K22 75 by unfold Cap10; decide +kernel) prodw))
  have prodSn := (Strided10.plus (Strided10.scaleL (show Cap10 K22 75 by unfold Cap10; decide +kernel) (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.scaleL a.xpM1 a.xup1) (Strided10.scaleL a.xpM2 a.xup2)) (Strided10.scaleL a.xpM3 a.xup3)) (Strided10.scaleL a.xpM4 a.xup4)) (Strided10.scaleL a.xpM5 a.xup5)) (Strided10.scaleL a.xpM6 a.xup6)) (Strided10.scaleL a.xpM7 a.xup7)) a.xtl)) (Strided10.scaleL a.cS a.xuon))
  have prodB := (Strided10.scaleL (show Cap10 K22 75 by unfold Cap10; decide +kernel) (Strided10.plus (Strided10.scaleL a.xdB0 a.xua0) (Strided10.scaleL a.xdB1 a.xua1)))
  have prodBoff := (Strided10.scaleL (show Cap10 kB 127 by unfold Cap10; decide +kernel) (Strided10.plus a.xua0 a.xua1))
  have fuse (x : ℕ) (f : ℕ → Bool) : Node10.force x f = f x := rfl
  simp only [Node10.side1A, fuse, Bool.and_eq_true] at ok
  have g0 := Strided10.cmp (Strided10.plus prodSp prodB) (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.scaleR a.xvsp (show Cap10 kv 115 by unfold Cap10; decide +kernel)) prodSn) prodBoff) (Strided10.scaleL a.xpsigP a.xuon)) (by decide) (by decide) hit lt ok.1.1.1
  have g1 := Strided10.cmp (Strided10.plus prodSp prodBoff) (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.scaleR a.xvsm (show Cap10 kv 115 by unfold Cap10; decide +kernel)) prodSn) prodB) (Strided10.scaleL a.xpsigM a.xuon)) (by decide) (by decide) hit lt ok.1.1.2
  have g2 := Strided10.cmp (Strided10.scaleR a.xvwu (show Cap10 kw 69 by unfold Cap10; decide +kernel)) (Strided10.plus prodw (Strided10.scaleL (show Cap10 kW 41 by unfold Cap10; decide +kernel) a.xuon)) (by decide) (by decide) hit lt ok.1.2
  have g3 := Strided10.cmp (Strided10.plus (Strided10.plus (Strided10.scaleL a.xdw0 a.xuv0) (Strided10.scaleL a.xdw1 a.xuv1)) (Strided10.scaleL (show Cap10 kR 93 by unfold Cap10; decide +kernel) a.xuon)) (Strided10.plus (Strided10.scaleR a.xvwr (show Cap10 kw 69 by unfold Cap10; decide +kernel)) (Strided10.scaleL a.cW a.xuon)) (by decide) (by decide) hit lt ok.2
  exact ⟨g0,g1,g2,g3⟩

def NodeScalarCheck10 (u : Uni) (tl : ℕ) (d : Knot) (p : Pol) (row wor e : ℕ) (v : Base) : Prop :=
  let x00 := d.m0 *' d.x0
  let x01 := d.m0 *' d.x1 +' d.m1 *' d.x0
  let x11 := d.m1 *' d.x1
  let y00 := d.m0 *' d.y0
  let y01 := d.m0 *' d.y1 +' d.m1 *' d.y0
  let y11 := d.m1 *' d.y1
  let z00 := d.m0 *' d.z0
  let z01 := d.m0 *' d.z1 +' d.m1 *' d.z0
  let z11 := d.m1 *' d.z1
  let e00 := d.x0 *' d.x0 +' d.y0 *' d.y0 +' d.z0 *' d.z0
  let e01 := d.x0 *' d.x1 +' d.y0 *' d.y1 +' d.z0 *' d.z1
  let e11 := d.x1 *' d.x1 +' d.y1 *' d.y1 +' d.z1 *' d.z1
  let Xn := 2 *' bO *' (d.m0 *' u.q0 +' d.m1 *' u.q1)
  let Xp := 2 *' (x00 *' u.Q0 +' x01 *' u.Q1 +' x11 *' u.Q2)
  let Yn := 2 *' bO *' (d.m0 *' u.r0 +' d.m1 *' u.r1)
  let Yp := 2 *' (y00 *' u.R0 +' y01 *' u.R1 +' y11 *' u.R2)
  let Zn := 4 *' bO *' (d.m0 *' u.s0 +' d.m1 *' u.s1)
  let Zp := 4 *' (z00 *' u.S0 +' z01 *' u.S1 +' z11 *' u.S2)
  let w := d.w0 *' u.a0 +' d.w1 *' u.a1
  let Sp := u.hr *' kr +' (p.sum *' kM +' kS) *' u.on +' K1 *' (d.A0 *' u.a0 +' d.A1 *' u.a1) +' K22 *' w +' 2 *' bO *' ((x00 +' y00 +' z00) *' u.b0 +' (x01 +' y01 +' z01) *' u.b1 +' (x11 +' y11 +' z11) *' u.b2)
  let Sn := K22 *' (p.M1 *' u.p1 +' p.M2 *' u.p2 +' p.M3 *' u.p3 +' p.M4 *' u.p4 +' p.M5 *' u.p5 +' p.M6 *' u.p6 +' p.M7 *' u.p7 +' tl) +' km *' (d.m0 *' u.a0 +' d.m1 *' u.a1) +' (d.m0 *' e00 *' u.c0 +' (d.m1 *' e00 +' 2 *' d.m0 *' e01) *' u.c1 +' (d.m0 *' e11 +' 2 *' d.m1 *' e01) *' u.c2 +' d.m1 *' e11 *' u.c3) +' (Node10.feeS (Node10.lane row 1 +' Node10.lane row 5 -' jU) e) *' u.on
  let B := K22 *' (d.B0 *' u.a0 +' d.B1 *' u.a1)
  let Boff := kB *' (u.a0 +' u.a1)
  v.sp *' kv +' Sn +' Boff +' p.sigP *' u.on ≤ Sp +' B ∧
  v.sm *' kv +' Sn +' B +' p.sigM *' u.on ≤ Sp +' Boff ∧
  v.P *' ku +' Xn +' Yn +' (Node10.feeU (Node10.lane row 3) e) *' u.on ≤ Xp +' Yp +' kU *' u.on ∧
  v.Q *' ku +' Xn +' Yp +' (Node10.feeU (Node10.lane row 2) e) *' u.on ≤ Xp +' Yn +' kU *' u.on ∧
  v.rp *' ku +' Zn +' (Node10.feeU (Node10.lane row 4) e) *' u.on ≤ Zp +' kZ *' u.on ∧
  v.rm *' ku +' Zp +' (Node10.feeU (Node10.lane wor 4) e) *' u.on ≤ Zn +' kZ *' u.on ∧
  w +' kW *' u.on ≤ v.wu *' kw ∧
  v.wr *' kw +' (Node10.feeW (Node10.lane row 0) e) *' u.on ≤ d.w0 *' u.v0 +' d.w1 *' u.v1 +' kR *' u.on

structure Inputs10 (u : Uni) (tl : ℕ) (d : Knot) (p : Pol) (row wor e : ℕ) (v : Base)
  (us : ℕ → Uni) (ts : ℕ → ℕ) (vs : ℕ → Base) : Prop where
  xdm0 : Cap10 d.m0 64
  xdm1 : Cap10 d.m1 64
  xdx0 : Cap10 d.x0 64
  xdx1 : Cap10 d.x1 64
  xdy0 : Cap10 d.y0 64
  xdy1 : Cap10 d.y1 64
  xdz0 : Cap10 d.z0 64
  xdz1 : Cap10 d.z1 64
  xdA0 : Cap10 d.A0 64
  xdA1 : Cap10 d.A1 64
  xdB0 : Cap10 d.B0 64
  xdB1 : Cap10 d.B1 64
  xdw0 : Cap10 d.w0 64
  xdw1 : Cap10 d.w1 64
  xpM1 : Cap10 p.M1 64
  xpM2 : Cap10 p.M2 64
  xpM3 : Cap10 p.M3 64
  xpM4 : Cap10 p.M4 64
  xpM5 : Cap10 p.M5 64
  xpM6 : Cap10 p.M6 64
  xpM7 : Cap10 p.M7 64
  xpsum : Cap10 p.sum 64
  xpsigP : Cap10 p.sigP 210
  xpsigM : Cap10 p.sigM 210
  xuon : Strided10 u.on (fun j => (us j).on) 80
  xua0 : Strided10 u.a0 (fun j => (us j).a0) 80
  xua1 : Strided10 u.a1 (fun j => (us j).a1) 80
  xub0 : Strided10 u.b0 (fun j => (us j).b0) 80
  xub1 : Strided10 u.b1 (fun j => (us j).b1) 80
  xub2 : Strided10 u.b2 (fun j => (us j).b2) 80
  xuc0 : Strided10 u.c0 (fun j => (us j).c0) 80
  xuc1 : Strided10 u.c1 (fun j => (us j).c1) 80
  xuc2 : Strided10 u.c2 (fun j => (us j).c2) 80
  xuc3 : Strided10 u.c3 (fun j => (us j).c3) 80
  xuq0 : Strided10 u.q0 (fun j => (us j).q0) 80
  xuq1 : Strided10 u.q1 (fun j => (us j).q1) 80
  xuQ0 : Strided10 u.Q0 (fun j => (us j).Q0) 80
  xuQ1 : Strided10 u.Q1 (fun j => (us j).Q1) 80
  xuQ2 : Strided10 u.Q2 (fun j => (us j).Q2) 80
  xur0 : Strided10 u.r0 (fun j => (us j).r0) 80
  xur1 : Strided10 u.r1 (fun j => (us j).r1) 80
  xuR0 : Strided10 u.R0 (fun j => (us j).R0) 80
  xuR1 : Strided10 u.R1 (fun j => (us j).R1) 80
  xuR2 : Strided10 u.R2 (fun j => (us j).R2) 80
  xus0 : Strided10 u.s0 (fun j => (us j).s0) 80
  xus1 : Strided10 u.s1 (fun j => (us j).s1) 80
  xuS0 : Strided10 u.S0 (fun j => (us j).S0) 80
  xuS1 : Strided10 u.S1 (fun j => (us j).S1) 80
  xuS2 : Strided10 u.S2 (fun j => (us j).S2) 80
  xuhr : Strided10 u.hr (fun j => (us j).hr) 80
  xup1 : Strided10 u.p1 (fun j => (us j).p1) 80
  xup2 : Strided10 u.p2 (fun j => (us j).p2) 80
  xup3 : Strided10 u.p3 (fun j => (us j).p3) 80
  xup4 : Strided10 u.p4 (fun j => (us j).p4) 80
  xup5 : Strided10 u.p5 (fun j => (us j).p5) 80
  xup6 : Strided10 u.p6 (fun j => (us j).p6) 80
  xup7 : Strided10 u.p7 (fun j => (us j).p7) 80
  xuv0 : Strided10 u.v0 (fun j => (us j).v0) 80
  xuv1 : Strided10 u.v1 (fun j => (us j).v1) 80
  xvsp : Strided10 v.sp (fun j => (vs j).sp) 64
  xvsm : Strided10 v.sm (fun j => (vs j).sm) 64
  xvP : Strided10 v.P (fun j => (vs j).P) 64
  xvQ : Strided10 v.Q (fun j => (vs j).Q) 64
  xvrp : Strided10 v.rp (fun j => (vs j).rp) 64
  xvrm : Strided10 v.rm (fun j => (vs j).rm) 64
  xvwu : Strided10 v.wu (fun j => (vs j).wu) 64
  xvwr : Strided10 v.wr (fun j => (vs j).wr) 64
  xtl : Strided10 tl ts 144
  cS : Cap10 (Node10.feeS (Node10.lane row 1 +' Node10.lane row 5 -' jU) e) 224
  cW : Cap10 (Node10.feeW (Node10.lane row 0) e) 224
  cP : Cap10 (Node10.feeU (Node10.lane row 3) e) 224
  cQ : Cap10 (Node10.feeU (Node10.lane row 2) e) 224
  cZ : Cap10 (Node10.feeU (Node10.lane row 4) e) 224
  cT : Cap10 (Node10.feeU (Node10.lane wor 4) e) 224

theorem unpack10 {u : Uni} {tl hh : ℕ} {d : Knot} {p : Pol} {row wor e : ℕ} {v : Base}
    {us : ℕ → Uni} {ts : ℕ → ℕ} {vs : ℕ → Base}
    (a : Inputs10 u tl d p row wor e v us ts vs)
    (ok : Node10.side1 u tl hh d p row wor e v = true)
    (i : ℕ) (hit : hh.testBit (576*i+575)=true) (lt : i<9) :
    NodeScalarCheck10 (us i) (ts i) d p row wor e (vs i) := by
  have prodx00 := (Cap10.times a.xdm0 a.xdx0)
  have prodx01 := (Cap10.plus (Cap10.times a.xdm0 a.xdx1) (Cap10.times a.xdm1 a.xdx0))
  have prodx11 := (Cap10.times a.xdm1 a.xdx1)
  have prody00 := (Cap10.times a.xdm0 a.xdy0)
  have prody01 := (Cap10.plus (Cap10.times a.xdm0 a.xdy1) (Cap10.times a.xdm1 a.xdy0))
  have prody11 := (Cap10.times a.xdm1 a.xdy1)
  have prodz00 := (Cap10.times a.xdm0 a.xdz0)
  have prodz01 := (Cap10.plus (Cap10.times a.xdm0 a.xdz1) (Cap10.times a.xdm1 a.xdz0))
  have prodz11 := (Cap10.times a.xdm1 a.xdz1)
  have prode00 := (Cap10.plus (Cap10.plus (Cap10.times a.xdx0 a.xdx0) (Cap10.times a.xdy0 a.xdy0)) (Cap10.times a.xdz0 a.xdz0))
  have prode01 := (Cap10.plus (Cap10.plus (Cap10.times a.xdx0 a.xdx1) (Cap10.times a.xdy0 a.xdy1)) (Cap10.times a.xdz0 a.xdz1))
  have prode11 := (Cap10.plus (Cap10.plus (Cap10.times a.xdx1 a.xdx1) (Cap10.times a.xdy1 a.xdy1)) (Cap10.times a.xdz1 a.xdz1))
  have prodXn := (Strided10.scaleL (Cap10.times (show Cap10 2 2 by unfold Cap10; decide +kernel) (show Cap10 bO 41 by unfold Cap10; decide +kernel)) (Strided10.plus (Strided10.scaleL a.xdm0 a.xuq0) (Strided10.scaleL a.xdm1 a.xuq1)))
  have prodXp := (Strided10.scaleL (show Cap10 2 2 by unfold Cap10; decide +kernel) (Strided10.plus (Strided10.plus (Strided10.scaleL prodx00 a.xuQ0) (Strided10.scaleL prodx01 a.xuQ1)) (Strided10.scaleL prodx11 a.xuQ2)))
  have prodYn := (Strided10.scaleL (Cap10.times (show Cap10 2 2 by unfold Cap10; decide +kernel) (show Cap10 bO 41 by unfold Cap10; decide +kernel)) (Strided10.plus (Strided10.scaleL a.xdm0 a.xur0) (Strided10.scaleL a.xdm1 a.xur1)))
  have prodYp := (Strided10.scaleL (show Cap10 2 2 by unfold Cap10; decide +kernel) (Strided10.plus (Strided10.plus (Strided10.scaleL prody00 a.xuR0) (Strided10.scaleL prody01 a.xuR1)) (Strided10.scaleL prody11 a.xuR2)))
  have prodZn := (Strided10.scaleL (Cap10.times (show Cap10 4 3 by unfold Cap10; decide +kernel) (show Cap10 bO 41 by unfold Cap10; decide +kernel)) (Strided10.plus (Strided10.scaleL a.xdm0 a.xus0) (Strided10.scaleL a.xdm1 a.xus1)))
  have prodZp := (Strided10.scaleL (show Cap10 4 3 by unfold Cap10; decide +kernel) (Strided10.plus (Strided10.plus (Strided10.scaleL prodz00 a.xuS0) (Strided10.scaleL prodz01 a.xuS1)) (Strided10.scaleL prodz11 a.xuS2)))
  have prodw := (Strided10.plus (Strided10.scaleL a.xdw0 a.xua0) (Strided10.scaleL a.xdw1 a.xua1))
  have prodSp := (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.scaleR a.xuhr (show Cap10 kr 111 by unfold Cap10; decide +kernel)) (Strided10.scaleL (Cap10.plus (Cap10.times a.xpsum (show Cap10 kM 135 by unfold Cap10; decide +kernel)) (show Cap10 kS 178 by unfold Cap10; decide +kernel)) a.xuon)) (Strided10.scaleL (show Cap10 K1 74 by unfold Cap10; decide +kernel) (Strided10.plus (Strided10.scaleL a.xdA0 a.xua0) (Strided10.scaleL a.xdA1 a.xua1)))) (Strided10.scaleL (show Cap10 K22 75 by unfold Cap10; decide +kernel) prodw)) (Strided10.scaleL (Cap10.times (show Cap10 2 2 by unfold Cap10; decide +kernel) (show Cap10 bO 41 by unfold Cap10; decide +kernel)) (Strided10.plus (Strided10.plus (Strided10.scaleL (Cap10.plus (Cap10.plus prodx00 prody00) prodz00) a.xub0) (Strided10.scaleL (Cap10.plus (Cap10.plus prodx01 prody01) prodz01) a.xub1)) (Strided10.scaleL (Cap10.plus (Cap10.plus prodx11 prody11) prodz11) a.xub2))))
  have prodSn := (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.scaleL (show Cap10 K22 75 by unfold Cap10; decide +kernel) (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.scaleL a.xpM1 a.xup1) (Strided10.scaleL a.xpM2 a.xup2)) (Strided10.scaleL a.xpM3 a.xup3)) (Strided10.scaleL a.xpM4 a.xup4)) (Strided10.scaleL a.xpM5 a.xup5)) (Strided10.scaleL a.xpM6 a.xup6)) (Strided10.scaleL a.xpM7 a.xup7)) a.xtl)) (Strided10.scaleL (show Cap10 km 82 by unfold Cap10; decide +kernel) (Strided10.plus (Strided10.scaleL a.xdm0 a.xua0) (Strided10.scaleL a.xdm1 a.xua1)))) (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.scaleL (Cap10.times a.xdm0 prode00) a.xuc0) (Strided10.scaleL (Cap10.plus (Cap10.times a.xdm1 prode00) (Cap10.times (Cap10.times (show Cap10 2 2 by unfold Cap10; decide +kernel) a.xdm0) prode01)) a.xuc1)) (Strided10.scaleL (Cap10.plus (Cap10.times a.xdm0 prode11) (Cap10.times (Cap10.times (show Cap10 2 2 by unfold Cap10; decide +kernel) a.xdm1) prode01)) a.xuc2)) (Strided10.scaleL (Cap10.times a.xdm1 prode11) a.xuc3))) (Strided10.scaleL a.cS a.xuon))
  have prodB := (Strided10.scaleL (show Cap10 K22 75 by unfold Cap10; decide +kernel) (Strided10.plus (Strided10.scaleL a.xdB0 a.xua0) (Strided10.scaleL a.xdB1 a.xua1)))
  have prodBoff := (Strided10.scaleL (show Cap10 kB 127 by unfold Cap10; decide +kernel) (Strided10.plus a.xua0 a.xua1))
  have fuse (x : ℕ) (f : ℕ → Bool) : Node10.force x f = f x := rfl
  simp only [Node10.side1, fuse, Bool.and_eq_true] at ok
  have g0 := Strided10.cmp (Strided10.plus prodSp prodB) (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.scaleR a.xvsp (show Cap10 kv 115 by unfold Cap10; decide +kernel)) prodSn) prodBoff) (Strided10.scaleL a.xpsigP a.xuon)) (by decide) (by decide) hit lt ok.1.1.1.1.1.1.1
  have g1 := Strided10.cmp (Strided10.plus prodSp prodBoff) (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.scaleR a.xvsm (show Cap10 kv 115 by unfold Cap10; decide +kernel)) prodSn) prodB) (Strided10.scaleL a.xpsigM a.xuon)) (by decide) (by decide) hit lt ok.1.1.1.1.1.1.2
  have g2 := Strided10.cmp (Strided10.plus (Strided10.plus prodXp prodYp) (Strided10.scaleL (show Cap10 kU 135 by unfold Cap10; decide +kernel) a.xuon)) (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.scaleR a.xvP (show Cap10 ku 106 by unfold Cap10; decide +kernel)) prodXn) prodYn) (Strided10.scaleL a.cP a.xuon)) (by decide) (by decide) hit lt ok.1.1.1.1.1.2
  have g3 := Strided10.cmp (Strided10.plus (Strided10.plus prodXp prodYn) (Strided10.scaleL (show Cap10 kU 135 by unfold Cap10; decide +kernel) a.xuon)) (Strided10.plus (Strided10.plus (Strided10.plus (Strided10.scaleR a.xvQ (show Cap10 ku 106 by unfold Cap10; decide +kernel)) prodXn) prodYp) (Strided10.scaleL a.cQ a.xuon)) (by decide) (by decide) hit lt ok.1.1.1.1.2
  have g4 := Strided10.cmp (Strided10.plus prodZp (Strided10.scaleL (show Cap10 kZ 134 by unfold Cap10; decide +kernel) a.xuon)) (Strided10.plus (Strided10.plus (Strided10.scaleR a.xvrp (show Cap10 ku 106 by unfold Cap10; decide +kernel)) prodZn) (Strided10.scaleL a.cZ a.xuon)) (by decide) (by decide) hit lt ok.1.1.1.2
  have g5 := Strided10.cmp (Strided10.plus prodZn (Strided10.scaleL (show Cap10 kZ 134 by unfold Cap10; decide +kernel) a.xuon)) (Strided10.plus (Strided10.plus (Strided10.scaleR a.xvrm (show Cap10 ku 106 by unfold Cap10; decide +kernel)) prodZp) (Strided10.scaleL a.cT a.xuon)) (by decide) (by decide) hit lt ok.1.1.2
  have g6 := Strided10.cmp (Strided10.scaleR a.xvwu (show Cap10 kw 69 by unfold Cap10; decide +kernel)) (Strided10.plus prodw (Strided10.scaleL (show Cap10 kW 41 by unfold Cap10; decide +kernel) a.xuon)) (by decide) (by decide) hit lt ok.1.2
  have g7 := Strided10.cmp (Strided10.plus (Strided10.plus (Strided10.scaleL a.xdw0 a.xuv0) (Strided10.scaleL a.xdw1 a.xuv1)) (Strided10.scaleL (show Cap10 kR 93 by unfold Cap10; decide +kernel) a.xuon)) (Strided10.plus (Strided10.scaleR a.xvwr (show Cap10 kw 69 by unfold Cap10; decide +kernel)) (Strided10.scaleL a.cW a.xuon)) (by decide) (by decide) hit lt ok.2
  exact ⟨g0,g1,g2,g3,g4,g5,g6,g7⟩
end
end T31.Node
