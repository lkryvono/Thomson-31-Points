module
public import T31.Certificates.QRest.QRest
public import T31.QPages
@[expose] public section
noncomputable section
namespace T31.Exit6.Pages
def Located (p : Pages) := ∀ n ∈ p.words, rest.knows n
theorem inside {x y : Pages} (k : Nat) (a : Located x) (b : Located y) :
    Located (join k x y) := by
  intro i e
  rcases List.mem_append.mp e with m|m
  · exact a i m
  · exact b i m

theorem locate {ids l : List Nat}
    (h : (ids.zip l).all rest.fetch = true) (e : (ids.zip l).map Prod.snd = l) : Located (small l) := by
  change ∀ n ∈ l, rest.knows n
  rw [← e]
  exact Rest.all restOK h
end T31.Exit6.Pages
end
