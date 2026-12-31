module
meta import T31Reader
public import T31.StarLookup
public import T31.StarMeaning

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

open T31.Net
-- One row is required to bear both literals.
def published (b : Size31) (d : Data31) : P.Entry := fun q f =>
  ∃ j, j<b.entries ∧ tagged d.price j ∧ field d.price (64*j) 29=q ∧
    field d.price (64*j+29) 24=f

def PriceOK (t : Tables31) (T : Target) (b : Size31) (d : Data31) :=
  P.PriceOK (allows t T) (published b d)

variable {a : Job} {k i j g c x l z w n m : Nat} {T : Target} {v : View} {row : Row}
    {s : State31} {t : Tables31} {d : Data31} {b : Size31} {run : Run31}

theorem laneField (h : n≤32) (s : lane x i<2^n) : field x (32*i) n=lane x i := by
  rw [← Nat.mod_eq_of_lt s,field,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  unfold lane
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)]

theorem givenFee (C : Sound (input t b d s)) (hi : i<b.terms) :
    proposed b d i=lane (input t b d s).fee i := by
  let a := input t b d s
  have sm : lane a.fee i<2^24 := Nat.lt_of_le_of_lt (C.priceBound hi) (by decide)
  rw [←laneField (by decide) sm,proposed]
  apply fieldCongr
  intro j hj
  let r := b.terms <<< 5
  change d.bill.testBit (96*b.terms+32*i+j) =
    ((d.bill >>> r >>> r >>> r) &&& (ones31 b.terms*4294967295)).testBit (32*i+j)
  have z : (ones31 b.terms*4294967295).testBit (32*i+j)=true := inWidth hi _ (by omega)
  rw [Nat.testBit_and,z,Bool.and_true,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight,show r=32*b.terms by exact comboWidth _,
    show 96*b.terms+32*i+j=32*b.terms+(32*b.terms+(32*b.terms+(32*i+j))) by omega]

theorem listed (C : Sound (input t b d s)) (hi : i<b.terms) {q : Nat}
    (loc : lookup31 b d q=0) (fit : FitsWord b.terms q) (size : lane q i<2^29) :
    published b d (lane q i) (lane (input t b d s).fee i) := by
  obtain ⟨j,h⟩ := localMatch _ _ _ loc fit _ hi size
  have two := fieldsAgree h
  exact ⟨j,h.1,h.2.1,two.1.trans (laneField (by decide) size),two.2.trans (givenFee C hi)⟩

theorem starLocal (e : Encoded t row v) (p : Proper T t v) (law : Rotation T)
    (budget : PriceOK t T b d) (st : Strip s) (cl : Clean s)
    (bi : (computeBill t b d s).bad=0)
    (loc : lookup31 b d ((input t b d s).query (radius t))=0)
    (h : Live s.active k) (src : agreesAt row s k) : False := by
  let a := input t b d s
  have C : Sound a := certify p.profile.prof st cl bi
  obtain ⟨cs,pos,nd,r,paid⟩ := amounts C (k:=k) h
  let q := a.query (radius t)
  have small : lane s.lane k < 4 :=
    smallBitBound (b:=2) (fun j hj lt => st.2 j hj lt k)
  apply Nat.not_le_of_lt paid
  apply budget _ small cs nd (fun j hj => (r j hj).lt)
    (fun j => lane q (pos j)) (fun j => lane a.fee (pos j))
  intro j hj
  have entry := r j hj
  obtain ⟨read,eq⟩ := readAt C cl p e src entry
  have ok := read.means entry law
  rw [eq] at ok
  have auth : allows t T (lane s.lane k) j (lane q (pos j)) := ok
  exact ⟨auth,listed C entry.width loc (queryWidth C _) (keyRange entry.lt small auth)⟩

theorem noStar (pay : ((payment t b d run).bad ||| lookup31 b d (payment t b d run).key)=0)
    (st : Strip (grouped run b d)) (h : Receipt false row run.archive)
    (e : Encoded t row v) (p : Proper T t v) (law : Rotation T)
    (budget : PriceOK t T b d) : False := by
  obtain ⟨bi,loc⟩ := Nat.or_eq_zero_iff.mp pay
  unfold payment at bi loc
  dsimp only at bi loc
  rw [sameError] at bi
  rw [priceKey] at loc
  have done : (price31 t b d run).bad=0 := bi
  have zero := activeGrouped done
  have clean := ((groupTracks run b d zero).2 (takeClean _ _)).1
  obtain ⟨k,live,eq⟩ := exported h (groupTracks run b d) zero
  exact starLocal e p law budget st clean bi loc live eq

end
end T31.Search.Packed.Star
