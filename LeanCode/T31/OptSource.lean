module
meta import T31Reader
public import T31.OptMarks

@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

variable {p : Packet} {T : Target} {v : View} {row : Row} {i j k x y n w c b a : Nat}

theorem Label.max {d l s : Nat} (h : Label d l s) : s<7 := by
  unfold Label at h
  split at h
  · split at h <;> omega
  · omega

theorem memberAt (t : Three Nat) (c : Nat) : contains t (t.get c) := by
  unfold Three.get contains
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

theorem indexBus {s : Bus} {n a b m : Nat} (act : a.testBit b=true)
    (q : eval s b n<m) (w : m≤2^n) (sm : m≤64) (sn : n≤64) (f : Nat → Nat) :
    (union m fun z => has a n s z &&& f z).testBit b = (f (eval s b n)).testBit b := by
  apply Bool.eq_iff_iff.mpr
  rw [atUnion sm]
  constructor
  · rintro ⟨z,hz,h⟩
    rw [Nat.testBit_and,Bool.and_eq_true,atHas sn (Nat.lt_of_lt_of_le hz w)] at h
    exact h.1.2.symm ▸ h.2
  · intro h
    exact ⟨_,q,by rw [Nat.testBit_and,Bool.and_eq_true,atHas sn (Nat.lt_of_lt_of_le q w)]
                  exact ⟨⟨act,rfl⟩,h⟩⟩

def Packet.source (p : Packet) (c : Nat) : Bus := fun k =>
  union 31 fun z => has p.active 5 (p.id c) z &&& repeatAt p.lg (p.corrected k) z

theorem Sequence.sourceAt (q : Sequence p i n) (ok : p.edges=0) (hj : j<n) (hc : c<3) :
    eval (p.source c) (64*i+j) 3=p.mark i ((p.names i j).get c) := by
  have sm := q.bound
  have lt : j<64 := by omega
  have hit : p.active.testBit (64*i+j)=true := (q.valid _ lt).mpr hj
  have eq := p.triEq i j c hc
  have u := q.indices ok hj (memberAt _ c)
  rw [←eq] at u ⊢
  unfold Packet.mark
  apply evalEq _ (upper _ _ _)
  intro k hk
  rw [Packet.source,indexBus hit (show eval (p.id c) (64*i+j) 5<31 from u)
    (by decide) (by decide) (by decide),repeated q.width lt _ _ (upper (p.id c) (64*i+j) 5),atBit _ _ hk]
  rfl

def encode (x y : Nat) := if x=6 ∧ y=6 then 49 else 7*x+y

def color (a : Nat) (x y : Bus) : Bus :=
  fun k => union 7 fun m => has a 3 x m &&&
    union 7 fun n => has a 3 y n &&& lit a (encode m n) k

theorem colorAt (h : a.testBit b=true) (s t : Bus)
    (hs : eval s b 3<7) (ht : eval t b 3<7) :
    eval (color a s t) b 6 = encode (eval s b 3) (eval t b 3) := by
  apply evalEq
  · unfold encode;split <;> omega
  intro k hk
  rw [color,indexBus h hs (by decide) (by decide) (by decide),
    indexBus h ht (by decide) (by decide) (by decide),atLit h]

end
end T31.Search.Packed.Wild
