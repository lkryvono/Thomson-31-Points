module
meta import T31Reader
public import T31.Close

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace T31.Search.Packed
variable {d : Edit} {i j a b l r h c : Nat} {t : Tables31} {v : View} {T : Target}

theorem Frame.nbrAt (f : Frame d i t v a b l r h) {x u : Nat} (hj : j<31) (hu : u<31)
    (key : Point x i u) : bit (d.nbr x) i j = true ↔ v.adj u j := by
  obtain ⟨s,t⟩ := f.links hj hu key
  rw [Edit.nbr,orBit,s,t,View.adj]

namespace Valid
variable (z : Valid d i t v T)
include z

theorem few (f : Frame d i t v a b l r h) (o : commonBound v a b) (hj : j<32) :
    bit (many d.w (d.nbr d.a &&& d.nbr d.b)) i j = false := by
  have sm := lowAnd (smallNbr (d:=d) z.small d.a) (d.nbr d.b)
  rw [Bool.eq_false_iff,Ne,manyBit sm z.hi hj]
  rintro ⟨k,hk,h1,m,hm,h2⟩
  have k31 : k<31 := by
    by_cases q : k=31
    · rw [q,smallBit sm z.hi] at h1
      contradiction
    omega
  have m31 : m<31 := by omega
  rw [andBit,f.nbrAt k31 f.left (onePoint f.edge.left),f.nbrAt k31 f.right (onePoint f.edge.right)] at h1
  rw [andBit,f.nbrAt m31 f.left (onePoint f.edge.left),f.nbrAt m31 f.right (onePoint f.edge.right)] at h2
  exact Nat.ne_of_lt hm (o _ _ h2.1 h2.2 h1.1 h1.2)

theorem skipAt (f : Frame d i t v a b l r h) {x y u w tip : Nat} (hx : x<v.n) (hy : y<v.n)
    (key : Point u i x) (base : Point w i y) (su : Small d.w u) (sw : Small d.w w)
    (hc : c<v.n) (hit : bit tip i c = true)
    (new : ¬v.adj x c) (room : v.drawn x < v.cap x) (room' : v.drawn c < v.cap c)
    (closing : closable v h y) : bit (d.skip t u tip w) i c = true := by
  have c31 := Nat.lt_of_lt_of_le hc z.real.size
  have c32 : c<32 := by omega
  have x31 := Nat.lt_of_lt_of_le hx z.real.size
  have y31 := Nat.lt_of_lt_of_le hy z.real.size
  have y32 : y<32 := by omega
  rw [Edit.skip,andBit,andBit,cutBit,Bool.eq_false_iff,Ne,orBit,f.nbrAt c31 x31 key,z.atFull hc,
    absent z.hi c32 (lowAndR _ su),bitZero,nonzeroIff z.hi c32 (lowAnd sw _)]
  refine ⟨⟨⟨hit,fun r => r.elim new (Nat.not_le_of_lt room')⟩,?_⟩,y,y32,?_⟩
  · intro j hj
    rw [Bool.eq_false_iff,Ne,andBit,key j hj]
    rintro ⟨g,rfl⟩
    exact Nat.not_le_of_lt room ((z.atFull hx).mp g)
  · rw [andBit,base y y32]
    exact ⟨rfl,z.closeAt f hy closing⟩

theorem optionsAt (f : Frame d i t v a b l r h) (sa : Small d.w d.a) (sb : Small d.w d.b)
    (co : Corners T v a b l r c h) : bit (d.options t) i c = true := by
  obtain ⟨hb,ha⟩ := z.real.dom co.base
  have hc := co.corner.1
  have c32 : c<32 := by omega
  have pa : Point d.a i a := onePoint f.edge.left
  have pb : Point d.b i b := onePoint f.edge.right
  have tbit := f.triangular z.small c32
  have ch := legalChildrenComplete z.real co z.valid.known
  unfold Edit.options
  dsimp only
  rw [muxBit]
  rcases ch with ⟨eq,hc'⟩|⟨ne,sparse,more⟩
  · rw [if_pos (tbit.mpr eq)]
    exact (f.tips hc).1.mpr hc'
  rw [if_neg (fun h => ne (tbit.mp h)),cutBit,orBit,orBit]
  refine ⟨?_,z.few f sparse c32⟩
  rcases more with ⟨ga,gb,other⟩|⟨hit,new,g,gg,cl⟩|⟨hit,new,g,gg,cl⟩
  · refine .inl (.inl ?_)
    rw [andBit,absent z.hi c32 (lowAndR _ (lowOr sa sb)),bitZero,Edit.vacant,orBit]
    constructor
    · rcases other with ⟨fresh,_⟩|⟨hole,ne1,ne2,na,nb,space⟩
      · exact .inr ((z.nextAt hc).mpr fresh)
      rcases co.whereC with ⟨old,_⟩|fresh
      case inr => exact .inr ((z.nextAt hc).mpr fresh)
      left
      rw [cutBit,f.here hc,Bool.eq_false_iff,Ne,orBit,orBit,orBit,orBit,pa c c32,pb c c32,
        f.nbrAt hc f.left pa,f.nbrAt hc f.right pb,z.notTight old space]
      exact ⟨hole,by simp [Ne.symm ne1,Ne.symm ne2,na,nb]⟩
    · intro k hk
      rw [Bool.eq_false_iff,Ne,andBit,orBit,pa k hk,pb k hk]
      rintro ⟨full,rfl|rfl⟩
      · exact Nat.not_le_of_lt ga ((z.atFull ha).mp full)
      · exact Nat.not_le_of_lt gb ((z.atFull hb).mp full)
  · have old := (z.valid.used c).mpr ⟨b,Or.symm (co.bcOld.mpr hit)⟩
    exact .inl (.inr (z.skipAt f ha hb pa pb sa sb old ((f.tips hc).2.mpr hit) new g gg cl))
  · have old := (z.valid.used c).mpr ⟨a,Or.symm (co.acOld.mpr hit)⟩
    exact .inr (z.skipAt f hb ha pb pa sb sa old ((f.tips hc).1.mpr hit) new g gg cl)

end Valid
end T31.Search.Packed
