module
public import T31.QuadBands

@[expose] public section
namespace T31.Quad
theorem batch_sound {d : Kind} {a b : Band} {l : List Tree}
    (h : batch d a b l = true) : ∀ c ∈ bands, ∃ t, checkBand qp d a b c t = true :=
  fun _ hc => walk_sound (f:=checkBand qp d a b) h hc
end T31.Quad

-- The local theorem audit includes private lemmas.
