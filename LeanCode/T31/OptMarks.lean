module
meta import T31Reader
public import T31.OptRead

@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

variable {p : Packet} {T : Target} {v : View} {row : Row} {i j k x y n w g : Nat}

theorem countFits (w x : Nat) : FitsWord w (count w x) := by
  have f (m) : FitsWord w (half w 16 m) :=
    fitRight _ (repeatSmall _ (by decide : stripe 16<4294967296))
  have b (z i : Nat) (hi : i<w) : lane (half w 16 z) i≤65535 := by
    rw [half,laneAnd,laneRepeat hi (by decide)]
    exact Nat.and_le_right
  have st (z : Nat) : FitsWord w (countStep w 16 z) := by
    refine Star.fitAdd (f z) (f (z >>> 16)) ?_
    intro i hi
    have := b z _ hi
    have := b (z >>> 16) _ hi
    omega
  exact st _

theorem countMax (hi : i<w) (x : Nat) : lane (count w x) i≤32 := by
  rw [popExact hi]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem readCount (hi : i<w) (x : Nat) (f : Nat → Bool)
    (test : ∀ j, j<32 → (bit x i j=true ↔ j<31 ∧ f j=true)) :
    lane (count w x) i=((List.range 31).filter f).length := by
  rw [popExact hi]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_range.filter _)).mpr
  intro j
  simp only [List.mem_filter,List.mem_range]
  exact ⟨fun ⟨lt,m⟩ => (test j lt).mp m,fun z => ⟨Nat.lt_succ_of_lt z.1,(test _ (by have := z.1;omega)).mpr z⟩⟩

namespace Packet
variable (p : Packet)
def large := threshold (degree p.w p.maps) 6
def lower := p.spare 0 ||| p.spare 1
def higher := p.spare 2 ||| p.spare 3 ||| p.spare 4
def small := cut p.lower p.large
def corrected : Bus
 | 0 => p.status 0 ||| cut p.unknown p.small
 | 1 => p.status 1
 | _ => p.status 2 &&& (flip p.w p.unknown ||| (p.small &&& p.higher))
def mark (i j : Nat) := eval p.corrected (32*i+j) 3
def raw (i j : Nat) := eval p.status (32*i+j) 3
def guard := ((p.status 1 &&& p.status 2) ^^^ p.unknown) ||| (p.status 0 &&& p.unknown)
def overdraw := union 5 p.deficit
end Packet

theorem atSpare (pf : Profile p.t) (hi : i<p.w) (hj : j<32) (g : Nat) :
    bit (p.spare g) i j=true ↔ lane (p.sizeOf g) i<classCount p.t (g+4) := by
  have sm := pf.bound (g+4)
  have l : classCount p.t (g+4)<2147483648 := by omega
  rw [Packet.spare,Packet.total,Packet.U,Packet.sizeOf,testOver hi hj (repeatSmall _ (by omega)) (Star.repLow _ l)
    (countSmall _ _),laneRepeat hi (by omega),decide_eq_true_eq]

theorem deduct (pf : Profile p.t) (ok : p.overdraw=0) (g : Nat) (hg : g<5) :
    ∀ j, j<p.w → lane (p.sizeOf g) j≤lane (p.total g) j := by
  intro i hi
  have sm := pf.bound (g+4)
  have off : bit (p.deficit g) i 0=false := by
    apply Bool.eq_false_iff.mpr
    intro z
    have on : p.overdraw.testBit (32*i+0)=true :=
      (atUnion (by decide : 5≤64) _ _).mpr ⟨_,hg,z⟩
    rw [ok,Nat.zero_testBit] at on
    contradiction
  rw [Packet.deficit,Packet.total,Packet.U,Packet.sizeOf,testOver hi (by decide) (countFits _ _)
      (countSmall _ _) (Star.repLow _ (by omega)),decide_eq_false_iff_not] at off
  exact Nat.le_of_not_gt off

namespace Draw
variable (d : Draw p i T v row)
include d
theorem labelIff (hg : g<5) (hj : j<32) :
    bit (p.labels g) i j=true ↔ j<31 ∧ v.lab j=g+4 := by
  rw [d.knownRead hj hg]
  exact ⟨fun e => ⟨Nat.lt_of_lt_of_le (d.proper.occ _ (by omega)) d.proper.real.size,e⟩,And.right⟩

theorem labeled (hg : g<5) : lane (p.sizeOf g) i =
    ((List.range 31).filter (fun j => v.lab j == g+4)).length := by
  apply readCount d.width
  intro j hj
  rw [d.labelIff hg hj,beq_iff_eq]

theorem spareAt (hg : g<5) (hj : j<32) : bit (p.spare g) i j=true ↔ v.free (g+4) := by
  have e : lane (p.sizeOf g) i=((List.range v.n).filter (fun j => v.lab j==g+4)).length := by
    rw [d.labeled hg]
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_range.filter _)).mpr
    intro k
    simp only [List.mem_filter,List.mem_range,beq_iff_eq]
    exact ⟨fun h => ⟨d.proper.occ _ (by have := h.2;omega),h.2⟩,
      fun h => ⟨Nat.lt_of_lt_of_le h.1 d.proper.real.size,h.2⟩⟩
  rw [atSpare d.prof d.width hj,e,d.enc.quota]

theorem light (hj : j<31) (lt : T.deg j≤5) : bit p.large i j=false := by
  have eq : total i j (degree p.w p.maps) ≤ T.deg j := by
    rw [degree,countEq i j _ (by simp),asFilter]
    by_cases q : j<v.n
    · obtain ⟨ns,nd,ok,len⟩ := d.enc.degree j q
      apply Nat.le_trans _ (d.proper.real.bounded q).1
      rw [len]
      apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
      intro y hy
      obtain ⟨l,e⟩ := List.mem_filter.mp hy
      have m := (d.adjRead (List.mem_range.mp l) hj).mp e
      exact (ok _).mpr (show v.adj j y from m.elim Or.inr Or.inl)
    · have h : ((List.range 31).filter fun z => bit (adj p.w p.maps z) i j)=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        obtain ⟨l,e⟩ := List.mem_filter.mp hy
        have m := (d.adjRead (List.mem_range.mp l) hj).mp e
        exact q ((d.enc.used _).mpr ⟨y,(show v.adj j y from m.elim Or.inr Or.inl)⟩)
      rw [h];exact Nat.zero_le _
  rw [Bool.eq_false_iff,Ne,Packet.large,
      (digits i j (degree p.w p.maps)).2 (by omega) 6 (by decide) (by decide)]
  omega
end Draw
end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

-- A known degree receives a definite label. A free degree receives either
-- its default label or the Wild token, 6.
def Label (degree known status : Nat) :=
  if known=0 then (status=(if degree≤5 then 2 else 3) ∨ status=6)
  else known=degree ∧ status<6

def marker (a b c : Bool) : Nat :=
  a.toNat + (if b then 2 else 0) + (if c then 4 else 0)
theorem three (s : Bus) (b : Nat) :
    eval s b 3=marker ((s 0).testBit b) ((s 1).testBit b) ((s 2).testBit b) := by
  simp only [eval,marker,Nat.zero_add,Nat.pow_zero]
  cases (s 0).testBit b <;> rfl

theorem clearBit (x y b : Nat) : (cut x y).testBit b=(x.testBit b && !y.testBit b) := by
  rw [cut,Nat.testBit_xor,Nat.testBit_or]
  cases x.testBit b <;> cases y.testBit b <;> rfl

variable {p : Packet} {T : Target} {v : View} {row : Row} {i j k x y n w g : Nat}

theorem markAt (hi : i<p.w) (hj : j<31) :
    p.mark i j=marker
      (bit (p.status 0) i j || (bit p.unknown i j && !bit p.small i j))
      (bit (p.status 1) i j)
      (bit (p.status 2) i j && (!bit p.unknown i j || (bit p.small i j && bit p.higher i j))) := by
  have act : (Words.rep p.w).testBit (32*i+j)=true := inWidth hi _ (by omega)
  rw [Packet.mark,three]
  simp only [Packet.corrected,bit,Nat.testBit_or,Nat.testBit_and,clearBit,flip,Nat.testBit_xor,act,
    Bool.true_xor]

theorem correctedKnown (a b c m n : Bool) :
    (b && c)=false →
    marker (a || (false && !m)) b (c && (!false || (m && n))) = marker a b c ∧
    marker a b c < 6 := by revert a b c m n;decide
theorem correctedOpen (a b c m n : Bool) :
    (b && c)=true → a=false →
    marker (a || (true && !m)) b (c && (!true || (m && n))) =
      if m then if n then 6 else 2 else 3 := by revert a b c m n;decide

namespace Draw
variable (d : Draw p i T v row)
include d
theorem guardEq (ok : p.guard=0) :
    (bit (p.status 1) i j && bit (p.status 2) i j) = bit p.unknown i j := by
  have eq : p.status 1 &&& p.status 2=p.unknown := xorMatch (leftZero ok)
  unfold bit
  rw [←Nat.testBit_and,eq]

theorem specific (ok : p.guard=0) (hj : j<31) (ne : v.lab j≠0) :
    p.mark i j=p.raw i j ∧ p.raw i j<6 := by
  have no := Bool.eq_false_iff.mpr (fun z => ne ((d.isUnknown hj).mp z))
  rw [markAt d.width hj,no,Packet.raw,three]
  exact correctedKnown _ _ _ _ _ ((d.guardEq ok).trans no)

theorem generic (ok : p.guard=0) (hj : j<31) (un : v.lab j=0) :
    p.mark i j = if bit p.small i j then if bit p.higher i j then 6 else 2 else 3 := by
  have yes := (d.isUnknown hj).mpr un
  have rev : p.unknown &&& p.status 0=0 := by rw [Nat.and_comm];exact rightZero ok
  have no : bit (p.status 0) i j=false := forbid rev yes
  rw [markAt d.width hj,yes]
  exact correctedOpen _ _ _ _ _ ((d.guardEq ok).trans yes) no

theorem truth (ok : p.guard=0) (hj : j<31) : Label (T.deg j) (v.lab j) (p.mark i j) := by
  unfold Label
  split
  next un =>
    have free := d.proper.real.openLab hj (.inr un)
    have bd := T.degrees _ hj
    have le : j<32 := by omega
    rw [d.generic ok hj un]
    by_cases q : T.deg j≤5
    · have low : bit p.lower i j=true := by
        rw [Packet.lower,orBit,d.spareAt (by decide) le,d.spareAt (by decide) le]
        rcases (show T.deg j=4 ∨ T.deg j=5 by omega) with e|e <;> rw [e] at free
        · exact .inl free
        · exact .inr free
      have sm := (cutBit _ _ _ _).mpr ⟨low,d.light hj q⟩
      change bit p.small i j=true at sm
      rw [sm,if_pos q,if_pos rfl];split <;> simp
    · have high : bit p.higher i j=true := by
        rw [Packet.higher,orBit,orBit,d.spareAt (by decide) le,d.spareAt (by decide) le,
          d.spareAt (by decide) le]
        rcases (show T.deg j=6 ∨ T.deg j=7 ∨ T.deg j=8 by omega) with e|e|e <;> rw [e] at free
        · exact .inl (.inl free)
        · exact .inl (.inr free)
        · exact .inr free
      rw [high,if_neg q];split <;> simp
  next q =>
    have z := d.specific ok hj q
    exact ⟨d.proper.real.exactLab (d.proper.occ _ q) q,by omega⟩
end Draw
end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

variable {p : Packet} {T : Target} {v : View} {row : Row} {i j k x y n w g l : Nat}

def price (c : Rates) (g l : Nat) :=
  min (readNat c.rates (32*(6*g+if l=6 then if g<2 then 2 else 3 else l)) 32) 3000000

def units (t : Tables31) (lab mark : Nat → Nat) (g l : Nat) :=
  if l=6 then classCount t (g+4)-((List.range 31).filter fun j => lab j == g+4).length
  else ((List.range 31).filter fun j => lab j == g+4 && mark j == l).length

namespace Packet
variable (p : Packet)
def remain (g : Nat) := p.total g - p.sizeOf g
def group (g l : Nat) :=
  if l=6 then p.remain g
  else count p.w (p.labels g &&& has (Words.rep p.w) 3 p.status l)
def term (r : Nat) := p.group (r/7) (r%7) * price p.cost (r/7) (r%7)
end Packet

theorem remEq (pf : Profile p.t) (ok : p.overdraw=0) (hi : i<p.w) (hg : g<5) :
    lane (p.remain g) i=classCount p.t (g+4)-lane (p.sizeOf g) i := by
  have cmp := deduct pf ok g hg
  have le : p.sizeOf g≤p.total g := wordOrder (show FitsWord p.w (p.sizeOf g) from countFits _ _) cmp
  have sm := pf.bound (g+4)
  rw [Packet.remain,laneSub le (fun j hj => cmp j (by omega)),Packet.total,Packet.U,
    laneRepeat hi (by omega)]

theorem groupMax (pf : Profile p.t) (ok : p.overdraw=0) (hi : i<p.w) (hg : g<5) :
    lane (p.group g l) i≤32 := by
  unfold Packet.group
  split
  · rw [remEq pf ok hi hg]; have := pf.bound (g+4);omega
  · exact countMax hi _

theorem costMax (pf : Profile p.t) (ok : p.overdraw=0) (hi : i<p.w) (hg : g<5) (l : Nat) :
    lane (p.group g l) i*price p.cost g l ≤ 96000000 :=
  Nat.le_trans (Nat.mul_le_mul (groupMax pf ok hi hg) (Nat.min_le_right _ 3000000)) (by decide)

theorem termEq (pf : Profile p.t) (ok : p.overdraw=0) (hi : i<p.w) (hk : k<35) :
    lane (p.term k) i=lane (p.group (k/7) (k%7)) i*price p.cost (k/7) (k%7) := by
  apply laneTimes
  intro j hj
  exact Nat.lt_of_le_of_lt (costMax pf ok (by omega : j<p.w) (by omega : k/7<5) _) (by decide)

theorem Draw.groupEq (d : Draw p i T v row) (ok : p.overdraw=0) (gd : p.guard=0)
    (hg : g<5) (hl : l<7) :
    lane (p.group g l) i=units p.t v.lab (p.mark i) g l := by
  unfold Packet.group units
  split
  · rw [remEq d.prof ok d.width hg,d.labeled hg]
  · apply readCount d.width
    intro j hj
    have e : bit (has (Words.rep p.w) 3 p.status l) i j=true ↔ p.raw i j=l := by
      exact (atHas (by decide) (by omega : l<2^3) p.status).trans
        (and_iff_right (inWidth d.width j hj))
    rw [andBit,d.labelIff hg hj,e,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
    constructor
    · rintro ⟨⟨lt,u⟩,s⟩
      exact ⟨lt,u,(d.specific gd lt (by omega)).1.trans s⟩
    · rintro ⟨lt,u,s⟩
      exact ⟨⟨lt,u⟩,(d.specific gd lt (by omega)).1.symm.trans s⟩

end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

def accumulate (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | k+1 => accumulate f k + f k

def correction (t : Tables31) (c : Rates) (lab mark : Nat → Nat) :=
  accumulate (fun k => units t lab mark (k/7) (k%7)*price c (k/7) (k%7)) 35

def Packet.amount (p : Packet) := accumulate p.term 35

variable {p : Packet} {T : Target} {v : View} {row : Row} {i j k x y n w g l : Nat}

theorem laneAcc {f : Nat → Nat} {m : Nat}
    (max : n*m < 4294967296)
    (bound : ∀ i, i<w → ∀ k, k<n → lane (f k) i≤m)
    (hi : i<w) :
    lane (accumulate f n) i=accumulate (fun k => lane (f k) i) n ∧
    lane (accumulate f n) i≤n*m := by
  induction n generalizing i with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [Nat.succ_mul] at max ⊢
    have low (j) (hj : j<w) := ih (by omega)
      (fun r hr s hs => bound r hr s (Nat.lt_succ_of_lt hs)) hj
    have one (j) (hj : j<w) := bound j hj n (Nat.lt_succ_self _)
    rw [accumulate,accumulate,laneAdd]
    · exact ⟨congrArg (· + lane (f n) i) (low i hi).1,Nat.add_le_add (low i hi).2 (one i hi)⟩
    · intro j hj
      exact Nat.lt_of_le_of_lt (Nat.add_le_add (low j (by omega)).2 (one j (by omega))) max

theorem accEq {f g : Nat → Nat} (h : ∀ k, k<n → f k=g k) : accumulate f n=accumulate g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [accumulate,accumulate,h n (by omega),ih (fun k hk => h k (by omega))]

theorem amountEq (pf : Profile p.t) (ok : p.overdraw=0) (hi : i<p.w) :
    lane p.amount i=accumulate (fun k => lane (p.term k) i) 35 ∧
    lane p.amount i≤3360000000 := by
  apply laneAcc (m:=96000000) (by decide : 35*96000000<4294967296) _ hi
  intro j hj k hk
  rw [termEq pf ok hj hk]
  exact costMax pf ok hj (by omega) _

theorem Draw.correct (d : Draw p i T v row) (ok : p.overdraw=0) (gd : p.guard=0) :
    lane p.amount i=correction p.t p.cost v.lab (p.mark i) := by
  rw [(amountEq d.prof ok d.width).1]
  apply accEq
  intro k hk
  rw [termEq d.prof ok d.width hk,d.groupEq ok gd (by omega) (by omega)]

end
end T31.Search.Packed.Wild
