module
public import T31.NodeFeeCaps10
@[expose] public section
namespace T31.Node.Est
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form Node10 CaseGeometry Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {d : Data} {x y k n l e row wor tl : ℕ} {u : Uni} {v : Base}
   {us : ℕ → Uni} {vs : ℕ → Base} {ts : ℕ → ℕ}

structure UniCode (u : Uni) (us : ℕ → Uni) : Prop where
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

structure BaseCode (v : Base) (vs : ℕ → Base) : Prop where
  xvsp : Strided10 v.sp (fun j => (vs j).sp) 64
  xvsm : Strided10 v.sm (fun j => (vs j).sm) 64
  xvP : Strided10 v.P (fun j => (vs j).P) 64
  xvQ : Strided10 v.Q (fun j => (vs j).Q) 64
  xvrp : Strided10 v.rp (fun j => (vs j).rp) 64
  xvrm : Strided10 v.rm (fun j => (vs j).rm) 64
  xvwu : Strided10 v.wu (fun j => (vs j).wu) 64
  xvwr : Strided10 v.wr (fun j => (vs j).wr) 64

theorem inputsA (sp : SpanOK d k l) (hx : x < 65536) (hy : y < 65536)
    (a : UniCode u us) (b : BaseCode v vs) (r : Strided10 tl ts 144) :
    Inputs10A u tl (readK d n k) (readP d n x y) row (eWord d k l) v us ts vs := by
  have E := e_cap sp
  exact ⟨
    at_cap (b:=56) (by decide) _ _, at_cap (b:=56) (by decide) _ _, at_cap (b:=40) (by decide) _ _,
    at_cap (b:=40) (by decide) _ _, charge_cap d n 0, charge_cap d n 1,
    charge_cap d n 2, charge_cap d n 3, charge_cap d n 4,
    charge_cap d n 5, charge_cap d n 6, sum_cap d n x y,
    shift_cap hx, shift_cap hy, a.xuon,
    a.xua0, a.xua1, a.xuhr,
    a.xup1, a.xup2, a.xup3,
    a.xup4, a.xup5, a.xup6,
    a.xup7, a.xuv0, a.xuv1,
    b.xvsp, b.xvsm, b.xvwu,
    b.xvwr, r, feeS_cap E row,
    feeW_cap E row⟩

theorem inputs (sp : SpanOK d k l) (hx : x < 65536) (hy : y < 65536)
    (a : UniCode u us) (b : BaseCode v vs) (r : Strided10 tl ts 144) :
    Inputs10 u tl (readK d n k) (readP d n x y) row wor (eWord d k l) v us ts vs := by
  have E := e_cap sp
  exact ⟨
    at_cap (b:=40) (by decide) _ _, at_cap (b:=40) (by decide) _ _, at_cap (b:=48) (by decide) _ _,
    at_cap (b:=48) (by decide) _ _, at_cap (b:=48) (by decide) _ _, at_cap (b:=48) (by decide) _ _,
    at_cap (b:=48) (by decide) _ _, at_cap (b:=48) (by decide) _ _, at_cap (b:=40) (by decide) _ _,
    at_cap (b:=40) (by decide) _ _, at_cap (b:=56) (by decide) _ _, at_cap (b:=56) (by decide) _ _,
    at_cap (b:=40) (by decide) _ _, at_cap (b:=40) (by decide) _ _, charge_cap d n 0,
    charge_cap d n 1, charge_cap d n 2, charge_cap d n 3,
    charge_cap d n 4, charge_cap d n 5, charge_cap d n 6,
    sum_cap d n x y, shift_cap hx, shift_cap hy,
    a.xuon, a.xua0, a.xua1,
    a.xub0, a.xub1, a.xub2,
    a.xuc0, a.xuc1, a.xuc2,
    a.xuc3, a.xuq0, a.xuq1,
    a.xuQ0, a.xuQ1, a.xuQ2,
    a.xur0, a.xur1, a.xuR0,
    a.xuR1, a.xuR2, a.xus0,
    a.xus1, a.xuS0, a.xuS1,
    a.xuS2, a.xuhr, a.xup1,
    a.xup2, a.xup3, a.xup4,
    a.xup5, a.xup6, a.xup7,
    a.xuv0, a.xuv1, b.xvsp,
    b.xvsm, b.xvP, b.xvQ,
    b.xvrp, b.xvrm, b.xvwu,
    b.xvwr, r, feeS_cap E row,
    feeW_cap E row, feeU_cap E row 3, feeU_cap E row 2,
    feeU_cap E row 4, feeU_cap E wor 4⟩
end
end T31.Node.Est
