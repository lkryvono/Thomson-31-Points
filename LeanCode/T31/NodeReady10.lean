module
public import T31.NodeScores10
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form Node10
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul

def score10A (u : Uni) (tl : ℕ) (d : Knot) (p : Pol) : Scores10 :=
  let w := d.w0 *' u.a0 +' d.w1 *' u.a1
  let Sp := u.hr *' kr +' (p.sum *' kM +' kS) *' u.on +' K22 *' w
  let Sn := K22 *' (p.M1 *' u.p1 +' p.M2 *' u.p2 +' p.M3 *' u.p3 +' p.M4 *' u.p4 +' p.M5 *' u.p5 +' p.M6 *' u.p6 +' p.M7 *' u.p7 +' tl)
  let B := K22 *' (d.B0 *' u.a0 +' d.B1 *' u.a1)
  let Boff := kB *' (u.a0 +' u.a1)
  ⟨Sp,Sn,B,Boff,0,0,0,0,0,0,w,d.w0 *' u.v0 +' d.w1 *' u.v1⟩

def score10 (u : Uni) (tl : ℕ) (d : Knot) (p : Pol) : Scores10 :=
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
  let Sn := K22 *' (p.M1 *' u.p1 +' p.M2 *' u.p2 +' p.M3 *' u.p3 +' p.M4 *' u.p4 +' p.M5 *' u.p5 +' p.M6 *' u.p6 +' p.M7 *' u.p7 +' tl) +' km *' (d.m0 *' u.a0 +' d.m1 *' u.a1) +' (d.m0 *' e00 *' u.c0 +' (d.m1 *' e00 +' 2 *' d.m0 *' e01) *' u.c1 +' (d.m0 *' e11 +' 2 *' d.m1 *' e01) *' u.c2 +' d.m1 *' e11 *' u.c3)
  let B := K22 *' (d.B0 *' u.a0 +' d.B1 *' u.a1)
  let Boff := kB *' (u.a0 +' u.a1)
  ⟨Sp,Sn,B,Boff,Xp,Xn,Yp,Yn,Zp,Zn,w,d.w0 *' u.v0 +' d.w1 *' u.v1⟩

variable {u : Uni} {d : Knot} {p : Pol} {row wor e tl i : ℕ} {v : ℕ → Base}
    {σ τ κ x : ℝ} {a b : Fees ℝ}

theorem ready10A (one : u.on = 1) (op : OppLanes row wor)
    (ok : NodeScalarCheck10A u tl d p row e (v i))
    (h : ApproxBare10 (score10A u tl d p) p σ τ κ x a b) :
    AtBare10 ((lanes10 false false v).part σ κ) a row e i x ∧
    AtBare10 ((lanes10 false true v).part τ κ) b wor e i x := by
  let c := score10A u tl d p
  let s := Node10.feeS (Node10.lane row 1 + Node10.lane row 5 - jU) e
  let r := Node10.feeW (Node10.lane row 0) e
  obtain ⟨P,M,W,R⟩ := ok
  have sp := (Scores10.s_pay (c:=c) (b:=c.Boff) (z:=p.sigP) (f:=s) (a:=c.B)
      (x:=(v i).sp) one P).trans h.sp
  have sm := (Scores10.s_pay (c:=c) (b:=c.B) (z:=p.sigM) (f:=s) (a:=c.Boff)
      (x:=(v i).sm) one M).trans h.sm
  have w := h.w.trans (Scores10.w_pay (c:=c) (x:=(v i).wu) one W)
  have z := (Scores10.r_pay (c:=c) (x:=(v i).wr) (f:=r) one R).trans h.r
  have eq := reversed10 op e
  exact ⟨⟨sp,w,z⟩,⟨by rw [eq.S];exact sm,by rw [h.same];exact w,
    by rw [h.same,eq.W];exact z⟩⟩

theorem ready10 (one : u.on = 1) (op : OppLanes row wor)
    (ok : NodeScalarCheck10 u tl d p row wor e (v i))
    (h : Approx10 (score10 u tl d p) p σ τ κ x a b) :
    ((lanes10 true false v).part σ κ).AtNode a row e i x ∧
    ((lanes10 true true v).part τ κ).AtNode b wor e i x := by
  let c := score10 u tl d p
  let s := Node10.feeS (Node10.lane row 1 + Node10.lane row 5 - jU) e
  let r := Node10.feeW (Node10.lane row 0) e
  let f (z n : ℕ) := Node10.feeU (Node10.lane z n) e
  obtain ⟨P,M,U,V,Z,T,W,R⟩ := ok
  have sp := (Scores10.s_pay (c:=c) (b:=c.Boff) (z:=p.sigP) (f:=s) (a:=c.B)
      (x:=(v i).sp) one P).trans h.sp
  have sm := (Scores10.s_pay (c:=c) (b:=c.B) (z:=p.sigM) (f:=s) (a:=c.Boff)
      (x:=(v i).sm) one M).trans h.sm
  have w := h.w.trans (Scores10.w_pay (c:=c) (x:=(v i).wu) one W)
  have z := (Scores10.r_pay (c:=c) (x:=(v i).wr) (f:=r) one R).trans h.r
  have up := (Scores10.u_pay (c:=c) (x:=(v i).P) (a:=c.Yp) (b:=c.Yn) (f:=f row 3) one U).trans h.P
  have vp := (Scores10.u_pay (c:=c) (x:=(v i).Q) (a:=c.Yn) (b:=c.Yp) (f:=f row 2) one V).trans h.Q
  have zp := (Scores10.z_pay (x:=(v i).rp) (a:=c.Zp) (b:=c.Zn) (f:=f row 4) one Z).trans h.rp
  have zm := (Scores10.z_pay (x:=(v i).rm) (a:=c.Zn) (b:=c.Zp) (f:=f wor 4) one T).trans h.rm
  have eq := reversed10 op e
  exact ⟨⟨sp,vp,up,zp,w,z⟩,⟨by rw [eq.S];exact sm,by rw [eq.U,h.u];exact up,
    by rw [eq.V,h.v];exact vp,zm,by rw [h.same];exact w,by rw [h.same,eq.W];exact z⟩⟩
end
end T31.Node
