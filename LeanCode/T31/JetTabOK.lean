module
public import T31.JetTables

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

set_option maxRecDepth 8192
open Set
structure OppLanes (p q : ℕ) : Prop where
  a : atN p 128 0 = atN q 128 0
  b : lane p 5 = lane q 5
  c : lane p 2 = lane q 3
  d : lane p 3 = lane q 2
  e : lane p 6 = lane q 7
  f : lane p 7 = lane q 6
  g : lane p 8 = lane q 9
  h : lane p 9 = lane q 8
  i : lane p 10 = lane q 11
  j : lane p 11 = lane q 10

structure Entry (v : Exp) (l r u c p q : ℕ) : Prop where
  mr : (mr4 l r v.w).h ≤ unb (lane p 0)
  C : v.C.k.h ≤ unb (lane p 1)
  A : v.a.k.h ≤ unb (lane p 2)
  B : v.b.k.h ≤ unb (lane p 3)
  Z : v.z.k.h ≤ unb (lane p 4)
  R : u + c ≤ unb (lane p 5)
  lo : neg v.z.x.l ≤ unb (lane p 6)
  hi : v.z.x.h ≤ unb (lane p 7)
  dl : neg v.z.v.l ≤ unb (lane p 8)
  dh : v.z.v.h ≤ unb (lane p 9)
  al : neg v.a.x.l ≤ unb (lane p 10)
  bl : neg v.b.x.l ≤ unb (lane p 11)
  invZ : neg v.z.k.l ≤ unb (lane q 4)
  opp : OppLanes p q
variable {d : Data} {dr k l r g p q : ℕ} {t : Tables} {a : ℕ → ℕ} {s : ℝ}

theorem smooth_entry (u : B4.smooth d dr (coeff d dr) k g r p q = true) :
    Entry (getE d dr k (at40 g 0) r (g >>> 80)) (at40 g 0) r (at40 g 1)
      (harmonic (coeff d dr) g) p q := by
  simp only [B4.smooth,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at u
  rcases u with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b,t0⟩,t1⟩,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩,t7⟩,t8⟩,t9⟩
  rcases b with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,u0⟩,u1⟩,u2⟩,u3⟩,u4⟩,u5⟩,u6⟩,u7⟩,u8⟩,u9⟩,u10⟩,u11⟩,u12⟩
  exact ⟨u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12,⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩⟩

theorem Sensor.smooth_tab (u : Sensor d t a) (w : SpanK d k)
    (v : s ∈ Icc (knot d k) (endVal d k)) (ht : topology d = true)
    (hdr : dr<174) (ok : B4.smooth d dr (coeff d dr) k (t.span k) (geometry d (k+1)) p q = true) :
    Caps d dr k p s ∧ -(model d dr k).z.dd s ≤ lc q 4 ∧ OppLanes p q := by
  have K := smooth_entry ok
  have e := (u.ending (show k<d.k-1 by have := w.last; omega)).1
  have E := u.jet_ok w v dr
  have h : measuredP (at40 (t.span k) 0) ≤ s := by rw [e];exact v.1
  have M := mr_bound E.w (b:=geometry d (k+1)) ⟨h,v.2⟩ (u.inside w v)
  have D := u.direct_upper w v ht hdr
  exact ⟨⟨unit_hi M K.mr,unit_hi E.C.k.hi K.C,unit_hi E.a0.k.hi K.A,unit_hi E.b0.k.hi K.B,
    unit_hi E.z0.k.hi K.Z,unit_add D K.R,unit_lo E.z0.x.lo K.lo,unit_hi E.z0.x.hi K.hi,
    unit_lo E.z0.v.lo K.dl,unit_hi E.z0.v.hi K.dh,unit_lo E.a0.x.lo K.al,
    unit_lo E.b0.x.lo K.bl⟩,unit_lo E.z0.k.lo K.invZ,K.opp⟩

end
end T31.One.Lane.Fix
