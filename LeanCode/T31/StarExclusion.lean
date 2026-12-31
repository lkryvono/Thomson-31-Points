module
meta import T31Reader
public import T31.StarSettle

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

def Cleared (t : Tables31) (Ω : Family) (s : Run31) :=
  ∀ row T v, Receipt true row s.archive → Ω T v → Proper T t v → Encoded t row v → False

def billEnd (t : Tables31) (b : Size31) (d : Data31) (s : Run31) : Nat :=
  let bill := payment t b d s
  Nat.lor (end31 s b.slots) (Nat.lor bill.bad (lookup31 b d bill.key))

variable {t : Tables31} {Ω : Family} {b : Size31} {d : Data31} {i n : Nat}
    {s : Run31}

theorem deny (atlas : Atlas t Ω)
    (prices : ∀ T v, Ω T v → Proper T t v → Rotation T ∧ PriceOK t T b d)
    (ok : billEnd t b d (runFrom t s b.levels)=0)
    (cl : Clean s.frontier) (start : Strip s.archive) (tidy : Tidy s.frontier)
    (fold : Cleared t Ω (runFrom t s b.levels)) : ¬ Subsumes (Models t Ω) s.frontier := by
  obtain ⟨last,bill⟩ := Nat.or_eq_zero_iff.mp ok
  apply replay atlas b.levels b.slots last tidy
  rintro f row seen ⟨T,v,h,p,e,_⟩
  cases f with
  | true => exact fold _ _ _ seen h p e
  | false =>
    obtain ⟨law,budget⟩ := prices T v h p
    exact noStar bill (endStrip last cl start) seen e p law budget

theorem searchExclusion (atlas : Atlas t Ω)
    (prices : ∀ T v, Ω T v → Proper T t v → Rotation T ∧ PriceOK t T b d)
    (header : ReadyHeader d.root)
    (ok : billEnd t b d (levels31 t d b.levels)=0)
    (fold : Cleared t Ω (levels31 t d b.levels)) : ¬ Models t Ω (rawRow d.root) := by
  intro root
  have live : Live (root31 d.root).active 0 := by
    intro j hj
    change (2^32-1 : Nat).testBit (32*0+j) = true
    rw [Nat.testBit_two_pow_sub_one,Nat.mul_zero,Nat.zero_add]
    exact decide_eq_true hj
  rw [←singleRow] at root
  exact deny (s:=start31 d) atlas prices ok (cleanRoot _) base (baseTidy header) fold
    ⟨cleanRoot _,0,live,root⟩

theorem forestExclusion (atlas : Atlas t Ω)
    (prices : ∀ T v, Ω T v → Proper T t v → Rotation T ∧ PriceOK t T b d)
    (header : ReadyHeader d.root)
    (ok : billEnd t b d (fanEnd n t b d)=0)
    (fold : Cleared t Ω (fanEnd n t b d)) (hi : i<n) : ¬ Models t Ω (fanRow n d.root i) := by
  intro root
  have live : Live (fan31 n d.root).active i := fun _ h => activeFanBits hi h
  rw [←fanPayload hi] at root
  exact deny (s:=fanStart n d) atlas prices ok (fanClean n _) base (fanTidy n header) fold
    ⟨fanClean n _,i,live,root⟩

end
end T31.Search.Packed.Star
