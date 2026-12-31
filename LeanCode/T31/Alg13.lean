module
public import T31.Knot13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix.G13
open Speed
open Face (Branch Jet)
noncomputable section

structure Data (n : ℕ) (i : Branch) (r : ℝ) : Prop where
  coord : Fits (iv n 4) r
  φ : i.φ.dd r + i.tr.dd r ≤ v (at64 n 6)
  β : i.β.v r ≤ v (at64 n 7)
  μ : Mem (coeff n 8) (i.μ.v r)
  βdd : i.β.dd r ≤ v (at64 n 10)
  μdd : Mem (coeff n 11) (i.μ.dd r)
  μ2 : (i.μ.mul Jet.square).dd r ≤ v (at64 n 13)

def alg (x y z : ℕ) (a b c : Fix.Side) :=
  let uv := b.u.a c.u
  let nn := (lit (at64 x 6)).add ((exactI (at64 x 10)).xp uv).top
  let nn := nn.add ((lit (at64 y 7)).add (lit (at64 z 7))).twice
  let nn := nn.add (((exactI (at64 x 13)).s ((coeff x 11).xp uv)).xp (b.r.pp c.r).inv).top
  let e := ((coeff y 8).xp b.r).s ((coeff z 8).xp c.r)
  nn.add (((e.a e).m (b.u.s c.u)).xp (((a.u.pp a.r).pp b.r).pp c.r).inv).top

variable {i j k : Branch} {x y z : ℕ} {r s t : ℝ}
theorem Data.good (h : Data x i r) : Good (box x) r :=
  Mem.side (x:=input (iv x 4)) (fun _ => h.coord)

theorem from_lit {n : ℕ} {a : ℝ} (h : a ≤ v n) : High (lit n) a := fun _ => h

theorem Data.alg (a : Data x i r) (b : Data y j s) (c : Data z k t) (ps : 0<s) (pt : 0<t) :
    High (G13.alg x y z (box x) (box y) (box z)) (Face.P16.alg i j k r s t) := by
  have uv := b.good.len.add c.good.len
  have f := (from_lit a.φ).add (((exact_mem (at64 x 10)).xp uv).top.mono
    (mul_le_mul_of_nonneg_right a.βdd (by positivity : 0 ≤ s^2+t^2)))
  have g := f.add ((from_lit b.β).add (from_lit c.β)).twice
  have l := ((exact_mem (at64 x 13)).s (a.μdd.xp uv)).xp (b.good.rmem.pp c.good.rmem).inv
  have l' := l.top.mono (mul_le_mul_of_nonneg_right
    (sub_le_sub a.μ2 (le_refl (i.μ.dd r * (s^2+t^2)))) (by positivity : 0 ≤ (s*t)⁻¹))
  have e := (b.μ.xp b.good.rmem).s (c.μ.xp c.good.rmem)
  have w := (((a.good.len.pp a.good.rmem).pp b.good.rmem).pp c.good.rmem).inv
  have q := (g.add l').add (((e.add e).mul (b.good.len.s c.good.len)).xp w).top
  convert q using 1 <;> try rfl
  unfold Face.P16.alg
  simp only [div_eq_mul_inv,← pow_succ]
  ring

end
end T31.Fix.G13
