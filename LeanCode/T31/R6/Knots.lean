module
public import T31.R6.Fence

@[expose] public section
namespace T31.Rims.Outer
open Face Two
set_option maxHeartbeats 1300000
structure Knot where
  x : ℤ
  A : ℤ
  B : ℤ
  m : ℤ
  M : ℤ
structure Band where
  a : ℤ
  b : ℤ
  A : ℤ
  bl : ℤ
  bu : ℤ
  ml : ℤ
  mu : ℤ
  ql : ℤ
  qu : ℤ
  b0 : ℤ
  l : ℤ
  u : ℤ

namespace Table
variable (t : Table) (L : Radius) (z : ℕ)
def endpoint (i : Knot) :=
  node i.x ((t.A L z).belowInv i.A) && node i.x ((t.B L z).below i.B) &&
  node i.x ((t.M L z).below i.m) && node i.x ((t.M L z).above i.M)

def span (i : Band) :=
  let v := t.M L z
  let b := t.B L z
  let r2 := v.timesR2.d.d
  strip i.a i.b ((t.A L z).d.d.aboveInv i.A) 4000 &&
  strip i.a i.b (b.d.d.below i.bl) && strip i.a i.b (b.d.d.above i.bu) &&
  strip i.a i.b (v.d.d.below i.ml) && strip i.a i.b (v.d.d.above i.mu) &&
  strip i.a i.b (r2.below i.ql) && strip i.a i.b (r2.above i.qu) &&
  strip i.a i.b (b.above i.b0) &&
  strip i.a i.b (v.below i.l) && strip i.a i.b (v.above i.u)

variable {t L z}
theorem hit (cert : verify t.h t.raw = true) {i : Knot} (hp : 0<dec i.x)
    (ok : t.endpoint L z i = true) :
    (t.c L).Hit z (dec i.x) (dec i.A) (dec i.B) (dec i.m) (dec i.M) := by
  simp only [endpoint,Bool.and_eq_true] at ok
  have a := RP.belowInv_ok (node_ok ok.1.1.1) hp
  have b := RP.below_ok (node_ok ok.1.1.2)
  have m := RP.below_ok (node_ok ok.1.2)
  have u := RP.above_ok (node_ok ok.2)
  rw [A_eq _ _ cert] at a
  rw [B_eq] at b
  rw [M_eq] at m u
  rw [mul_comm] at a b m u
  exact ⟨(div_le_iff₀ P16.pos).mpr a,(div_le_iff₀ P16.pos).mpr b,
    (div_le_iff₀ P16.pos).mpr m,(le_div_iff₀ P16.pos).mpr u⟩

theorem dd_A (cert : verify t.h t.raw = true) {r : ℝ} (hr : 0<r) :
    (t.A L z).d.d.atR r + P16.S / r^3 = P16.S*((t.c L).φ z).dd r := by
  have h := RP.jet_unique
    (j := (t.A L z).jet.add (Jet.scale (P16.S/2) Jet.recip)) (k:=Jet.scale P16.S ((t.c L).φ z))
    (t.A_eq L cert z) (fun x hx => ((t.A L z).jet_at x).add ((Jet.recip_at hx.ne').scale _))
    (fun x hx => ((t.c L).basic_at z hx).1.scale _) hr
  change (t.A L z).d.d.atR r + P16.S/2*(2/r^3) = _ at h
  exact Eq.trans (by ring) h

theorem dd (j : Jet) (p : RP) (val : ∀ x, p.atR x = P16.S*j.v x) (ok : ∀ x, 0<x → j.At x)
    {r : ℝ} (hr : 0<r) : p.d.d.atR r = P16.S*j.dd r :=
  RP.jet_unique (j:=p.jet) (k:=Jet.scale P16.S j) val (fun x _ => p.jet_at x)
    (fun x hx => (ok x hx).scale _) hr

theorem rail (cert : verify t.h t.raw = true) {i : Band} (ok : t.span L z i = true)
    {r : ℝ} (hr : 0<r) (lo : dec i.a ≤ r) (hi : r ≤ dec i.b) :
    (t.c L).Rail z r (dec i.A) (dec i.bl) (dec i.bu) (dec i.ml) (dec i.mu)
      (dec i.ql) (dec i.qu) (dec i.b0) (dec i.l) (dec i.u) := by
  simp only [span,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,j⟩,k⟩ := ok
  have aa := RP.aboveInv_ok (strip_ok a lo hi) hr
  have bl := RP.below_ok (strip_ok b lo hi)
  have bu := RP.above_ok (strip_ok c lo hi)
  have ml := RP.below_ok (strip_ok d lo hi)
  have mu := RP.above_ok (strip_ok e lo hi)
  have ql := RP.below_ok (strip_ok f lo hi)
  have qu := RP.above_ok (strip_ok g lo hi)
  have b0 := RP.above_ok (strip_ok h lo hi)
  have ll := RP.below_ok (strip_ok j lo hi)
  have uu := RP.above_ok (strip_ok k lo hi)
  rw [dd_A cert hr,mul_comm] at aa
  rw [dd _ _ (t.B_eq L z) (fun x hx => ((t.c L).basic_at z hx).2.1) hr,mul_comm] at bl bu
  rw [dd _ _ (t.M_eq L z) (fun x hx => ((t.c L).basic_at z hx).2.2) hr,mul_comm] at ml mu
  have mq := dd (((t.c L).μ z).mul Jet.square) (t.M L z).timesR2
    (fun x => by rw [RP.eval_r2,M_eq];simp only [Jet.mul,Jet.square,mul_assoc])
    (fun x hx => (((t.c L).basic_at z hx).2.2).mul (Jet.square_at x)) hr
  rw [mq,mul_comm] at ql qu
  rw [B_eq,mul_comm] at b0
  rw [M_eq,mul_comm] at ll uu
  exact ⟨(le_div_iff₀ P16.pos).mpr aa,
    ⟨(div_le_iff₀ P16.pos).mpr bl,(le_div_iff₀ P16.pos).mpr bu⟩,
    ⟨(div_le_iff₀ P16.pos).mpr ml,(le_div_iff₀ P16.pos).mpr mu⟩,
    ⟨(div_le_iff₀ P16.pos).mpr ql,(le_div_iff₀ P16.pos).mpr qu⟩,
    (le_div_iff₀ P16.pos).mpr b0,⟨(div_le_iff₀ P16.pos).mpr ll,(le_div_iff₀ P16.pos).mpr uu⟩⟩

end Table
end T31.Rims.Outer
