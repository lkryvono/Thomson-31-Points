module
public import T31.Beta11
@[expose] public section
noncomputable section
namespace T31.Node.Red
open T31.One Lane Lane.Fix Cert T31.Face Est Record Node10
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
def walkBeta (d : Data) (geo : ℕ → ℕ → ℕ → Tree3) (f hm goal : ℕ) (long : Bool) (tgt : ℤ)
    (tips : ℕ → Tip d) (x y z : Edge) :=
  edgeOK d f 0 long x && edgeOK d f 1 long y && edgeOK d f 2 long z &&
  betaTrial d geo f hm goal long tgt (tips 0) 0 1 2 0 0 0 false x y z &&
  betaTrial d geo f hm goal long tgt (tips 1) 0 1 2 0 0 1 false x y z &&
  betaTrial d geo f hm goal long tgt (tips 2) 0 1 2 0 0 2 false x y z &&
  betaTrial d geo f hm goal long tgt (tips 3) 2 0 1 0 0 1 false z x y &&
  betaTrial d geo f hm goal long tgt (tips 4) 0 1 2 0 1 1 false x y z &&
  betaTrial d geo f hm goal long tgt (tips 5) 0 1 2 0 1 2 false x y z &&
  betaTrial d geo f hm goal long tgt (tips 6) 2 0 1 0 0 2 false z x y &&
  betaTrial d geo f hm goal long tgt (tips 7) 0 2 1 0 1 2 true x z y &&
  betaTrial d geo f hm goal long tgt (tips 8) 0 1 2 0 2 2 false x y z &&
  betaTrial d geo f hm goal long tgt (tips 9) 1 2 0 0 0 1 false y z x &&
  betaTrial d geo f hm goal long tgt (tips 10) 1 2 0 0 1 1 false y z x &&
  betaTrial d geo f hm goal long tgt (tips 11) 1 0 2 0 1 2 true y x z &&
  betaTrial d geo f hm goal long tgt (tips 12) 2 0 1 0 1 1 false z x y &&
  betaTrial d geo f hm goal long tgt (tips 13) 0 1 2 1 1 1 false x y z &&
  betaTrial d geo f hm goal long tgt (tips 14) 0 1 2 1 1 2 false x y z &&
  betaTrial d geo f hm goal long tgt (tips 15) 2 0 1 0 1 2 false z x y &&
  betaTrial d geo f hm goal long tgt (tips 16) 2 0 1 1 1 2 false z x y &&
  betaTrial d geo f hm goal long tgt (tips 17) 0 1 2 1 2 2 false x y z &&
  betaTrial d geo f hm goal long tgt (tips 18) 1 2 0 0 0 2 false y z x &&
  betaTrial d geo f hm goal long tgt (tips 19) 1 2 0 0 1 2 false y z x &&
  betaTrial d geo f hm goal long tgt (tips 20) 1 2 0 0 2 2 false y z x &&
  betaTrial d geo f hm goal long tgt (tips 21) 2 1 0 0 1 2 true z y x &&
  betaTrial d geo f hm goal long tgt (tips 22) 1 2 0 1 1 2 false y z x &&
  betaTrial d geo f hm goal long tgt (tips 23) 1 2 0 1 2 2 false y z x &&
  betaTrial d geo f hm goal long tgt (tips 24) 2 0 1 0 2 2 false z x y &&
  betaTrial d geo f hm goal long tgt (tips 25) 2 0 1 1 2 2 false z x y &&
  betaTrial d geo f hm goal long tgt (tips 26) 0 1 2 2 2 2 false x y z
theorem walkBeta_ok {d : Data} {rows : ℕ → ℕ} {geo : ℕ → ℕ → ℕ → Tree3} {f hm goal : ℕ}
    {long : Bool} {tgt : ℤ} {x y z : Edge}
    (G : Universal11 d geo) (px : Paid d rows x.r) (py : Paid d rows y.r) (pz : Paid d rows z.r)
    {tips : ℕ → Tip d} (ok : walkBeta d geo f hm goal long tgt tips x y z = true) : FaceBound d f tgt := by
  simp only [walkBeta,Bool.and_eq_true] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩,h21⟩,h22⟩,h23⟩,h24⟩,h25⟩,h26⟩
  have X := place px a
  have Y := place py b
  have Z := place pz c
  exact cover27 (s:=x.r.extent) (t:=y.r.extent) (u:=z.r.extent)
    (by rw [X.fits,Y.fits,Z.fits];rfl)
    (betaTrial_ok G X Y Z (by decide) (by decide) (by decide) h0)
    (betaTrial_ok G X Y Z (by decide) (by decide) (by decide) h1)
    (betaTrial_ok G X Y Z (by decide) (by decide) (by decide) h2)
    (turn10 (turn10 (betaTrial_ok G Z X Y (by decide) (by decide) (by decide) h3)))
    (betaTrial_ok G X Y Z (by decide) (by decide) (by decide) h4)
    (betaTrial_ok G X Y Z (by decide) (by decide) (by decide) h5)
    (turn10 (turn10 (betaTrial_ok G Z X Y (by decide) (by decide) (by decide) h6)))
    (swap10 (turn10 (betaTrial_ok G X Z Y (by decide) (by decide) (by decide) h7)))
    (betaTrial_ok G X Y Z (by decide) (by decide) (by decide) h8)
    (turn10 (betaTrial_ok G Y Z X (by decide) (by decide) (by decide) h9))
    (turn10 (betaTrial_ok G Y Z X (by decide) (by decide) (by decide) h10))
    (swap10 (betaTrial_ok G Y X Z (by decide) (by decide) (by decide) h11))
    (turn10 (turn10 (betaTrial_ok G Z X Y (by decide) (by decide) (by decide) h12)))
    (betaTrial_ok G X Y Z (by decide) (by decide) (by decide) h13)
    (betaTrial_ok G X Y Z (by decide) (by decide) (by decide) h14)
    (turn10 (turn10 (betaTrial_ok G Z X Y (by decide) (by decide) (by decide) h15)))
    (turn10 (turn10 (betaTrial_ok G Z X Y (by decide) (by decide) (by decide) h16)))
    (betaTrial_ok G X Y Z (by decide) (by decide) (by decide) h17)
    (turn10 (betaTrial_ok G Y Z X (by decide) (by decide) (by decide) h18))
    (turn10 (betaTrial_ok G Y Z X (by decide) (by decide) (by decide) h19))
    (turn10 (betaTrial_ok G Y Z X (by decide) (by decide) (by decide) h20))
    (swap10 (turn10 (turn10 (betaTrial_ok G Z Y X (by decide) (by decide) (by decide) h21))))
    (turn10 (betaTrial_ok G Y Z X (by decide) (by decide) (by decide) h22))
    (turn10 (betaTrial_ok G Y Z X (by decide) (by decide) (by decide) h23))
    (turn10 (turn10 (betaTrial_ok G Z X Y (by decide) (by decide) (by decide) h24)))
    (turn10 (turn10 (betaTrial_ok G Z X Y (by decide) (by decide) (by decide) h25)))
    (betaTrial_ok G X Y Z (by decide) (by decide) (by decide) h26)
end T31.Node.Red
end
