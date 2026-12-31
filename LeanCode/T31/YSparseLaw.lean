module
meta import T31Reader
public import T31.YSparse
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild.SparseFee
noncomputable section

def high (w x : Nat) := x ||| Words.guard w
def step (w x : Nat) := high w x - ones31 w
def flag (w x : Nat) := ones31 w &&& ((x ||| step w x) >>> 31)
variable {x w i j : Nat}

theorem oneFits (w : Nat) : FitsWord w (ones31 w) := by
  simpa only [Nat.mul_one] using repeatSmall w (by decide : 1<4294967296)
theorem top (hi : i<w) (x : Nat) : (lane (high w x) i).testBit 31=true := by
  rw [high,laneOr,topLane hi,Nat.testBit_or]
  change (_ || true)=true
  simp
theorem low (hi : i<w) (x : Nat) (hj : j<31) :
    (lane (high w x) i).testBit j=bit x i j := by
  rw [high,laneOr,topLane hi,Nat.testBit_or,laneBit _ _ (by omega)]
  have lt : (2147483648:Nat).testBit j=false := by
    change (2^31:Nat).testBit j=false
    rw [Nat.testBit_two_pow]
    simp [show 31≠j by omega,show j≠31 by omega]
  rw [lt,Bool.or_false]

theorem past (hi : i<w) (hj : j<32) (on : (lane (high w x) i).testBit j=true) :
    bit (step w x) i j=true ↔ ∃ k, k<j ∧ bit x i k=true := by
  have cmp (r) (hr : r<w) : lane (ones31 w) r ≤ lane (high w x) r := by
    rw [laneOne hr]
    have h := top hr x
    rw [headBit _ (laneLt _ _),decide_eq_true_eq] at h
    omega
  rw [←laneBit _ _ hj,step,laneSub (wordOrder (oneFits _) cmp) (fun u hu => cmp u (by omega)),
    laneOne hi,predHit _ _ on]
  exact ⟨fun ⟨k,h,z⟩ => ⟨k,h,(low hi x (by omega : k<31)).symm.trans z⟩,
    fun ⟨k,h,z⟩ => ⟨k,h,(low hi x (by omega : k<31)).trans z⟩⟩

theorem flagPos (hi : i<w) (x : Nat) :
    bit (x ||| step w x) i 31=true ↔ ∃ k, k<32 ∧ bit x i k=true := by
  rw [orBit,past hi (by decide) (top hi x)]
  constructor
  · rintro (z|⟨k,h,z⟩)
    · exact ⟨31,by decide,z⟩
    · exact ⟨k,by omega,z⟩
  · rintro ⟨k,h,z⟩
    by_cases q : k=31
    · exact .inl (q ▸ z)
    · exact .inr ⟨k,by omega,z⟩

theorem single (hi : i<w) (ok : x &&& step w x=0) {j k : Nat}
    (hj : j<32) (a : bit x i j=true) (d : bit x i k=true) : j≤k := by
  by_cases q : k<j
  · have on : (lane (high w x) i).testBit j=true := by
      by_cases last : j=31
      · exact last.symm ▸ top hi x
      · rw [low hi x (by omega),a]
    have u := (andBit x (step w x) i j).mpr ⟨a,(past hi hj on).mpr ⟨k,q,d⟩⟩
    rw [ok,bit,Nat.zero_testBit] at u
    contradiction
  · omega

theorem flagLane (hi : i<w) (ok : x &&& step w x=0) :
    lane (flag w x) i=lane (count w x) i := by
  let L := (List.range 32).filter (bit x i ·)
  have mem (j : Nat) : j∈L ↔ j<32 ∧ bit x i j=true := by simp [L]
  rw [popExact hi,flag,laneAnd,laneOne hi,Nat.and_comm,oneDigit,laneBit _ _ (by decide),
    bit,Nat.testBit_shiftRight,Nat.add_zero,Nat.add_comm 31]
  change (bit (x ||| step w x) i 31).toNat = L.length
  by_cases q : ∃ k, k<32 ∧ bit x i k=true
  · rw [(flagPos hi x).mpr q]
    obtain ⟨k,h,d⟩ := q
    have eq : L.Perm [k] := by
      apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (by simp)).mpr
      intro j
      rw [mem,List.mem_singleton]
      exact ⟨fun ⟨u,v⟩ => Nat.le_antisymm (single hi ok u v d) (single hi ok h d v),fun o => o.symm ▸ ⟨h,d⟩⟩
    rw [eq.length_eq];rfl
  · have e := Bool.eq_false_iff.mpr (mt (flagPos hi x).mp q)
    have z : L=[] := List.eq_nil_iff_forall_not_mem.mpr fun j h => q ⟨j,(mem j).mp h⟩
    rw [z,e];rfl

theorem eqCount (w x : Nat) : qty w x=fast w x := by
  change Bool.rec (motive:=fun _ => Nat) (fast w x) (flag w x) (Nat.beq (x &&& step w x) 0)=_
  cases e : Nat.beq (x &&& step w x) 0
  · rfl
  · change flag w x=_
    rw [fastEq]
    have sm : FitsWord w (flag w x) := Nat.lt_of_le_of_lt Nat.and_le_left (oneFits w)
    have hit := Nat.eq_of_beq_eq_true e
    exact Nat.le_antisymm (wordOrder sm (fun _ q => Nat.le_of_eq (flagLane q hit)))
      (wordOrder (countFits w x) (fun _ q => Nat.le_of_eq (flagLane q hit).symm))

theorem creditEq (m : Nat) (find : Nat → Nat) (s : Ledger) :
    creditFast m find s=credit m find s := by simp only [creditFast,credit,eqCount]
theorem bookEq (m : Nat) (find : Nat → Nat) (z n : Nat) :
    book m find z n=audit m find z n := by simp only [book,audit,creditEq]
theorem same (t : Tables31) (a : Advice) (s : Run31) (z : Nat) :
    row t a s z=jointBill t a s z := by
  simp only [row,amount,budget,bookEq]
  rfl
theorem collected (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (s : Run31) (z : Nat)
    (u : Joint.before t b d a s z=0)
    (v : row t a s z=0) :
    close (Memo.method a) t b d a s=0 :=
  settledTogether t b d a s z u ((same _ _ _ _).symm.trans v)
end
end T31.Search.Packed.Wild.SparseFee
