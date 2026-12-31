module
meta import T31Reader
public import T31.OptBill

@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

namespace Packet
variable (p : Packet)
def heights := halves p.w (count (2*p.w) p.active)
def bound := ones31 (2*p.w)*p.cost.base + p.heights*p.cost.stride
def malformed := (p.cost.base-200000000) ||| (p.cost.stride-1000000)
def sheet (find : Nat → Nat) : Tab := ⟨2*p.w,p.slice,find⟩
def invoice (s : Ledger) := pad p.lg p.amount + halves p.w s.due
def finish (s : Ledger) :=
  cut (pad p.lg p.maps.active) (over (2*p.w) (restrict (2*p.w) (p.invoice s)) p.bound)
def settle (find : Nat → Nat) :=
  let s := (p.sheet find).run p.size
  (p.fault ||| p.malformed) ||| ((p.active ^^^ s.filled) ||| p.finish s)
end Packet

variable {p : Packet} {i j k n : Nat}

theorem htMax (hi : i<2*p.w) : lane p.heights i≤64 :=
  (halvesSpec (fun _ q => countMax q p.active) (by decide) hi).2

theorem limitEq (ok : p.malformed=0) (hi : i<2*p.w) :
    lane p.bound i=p.cost.base + lane p.heights i*p.cost.stride ∧ lane p.bound i<2147483648 := by
  have b := Nat.le_of_sub_eq_zero (leftZero ok)
  have s := Nat.le_of_sub_eq_zero (rightZero ok)
  have small (j) (hj : j<2*p.w) : lane p.heights j*p.cost.stride ≤ 64000000 :=
    Nat.mul_le_mul (htMax hj) s
  have eq (j) (hj : j<2*p.w) : lane (p.heights*p.cost.stride) j=lane p.heights j*p.cost.stride := by
    apply laneTimes
    exact fun r hr => Nat.lt_of_le_of_lt (small r (by omega)) (by decide)
  rw [Packet.bound,laneAdd,laneRepeat hi (by omega),eq _ hi]
  · have := small _ hi
    exact ⟨rfl,by omega⟩
  · intro j hj
    have q : j<2*p.w := by omega
    rw [eq j q,laneRepeat q (by omega)]
    have := small j q;omega

theorem Sequence.thresholdEq (q : Sequence p i n) (ok : p.malformed=0) :
    lane p.bound (2*i)=p.cost.base + p.cost.stride*n := by
  have hi := q.width
  have len := q.bound
  have h : ((List.range 64).filter (piBit p.active i)).Perm (List.range n) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) List.nodup_range).mpr
    intro j
    rw [List.mem_filter,List.mem_range,List.mem_range]
    exact ⟨fun z => (q.valid j z.1).mp z.2,fun z => ⟨by omega,(q.valid j (by omega)).mpr z⟩⟩
  rw [(limitEq ok (by omega : 2*i<2*p.w)).1,Packet.heights,count64 hi,h.length_eq,
    List.length_range,Nat.mul_comm n]

end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

variable {p : Packet} {T : Target} {v : View} {row : Row} {i j k n : Nat} {f : Nat → Nat}

theorem invEq (pf : Profile p.t) (h : Checked p) (hi : i<p.w) (f : Nat → Nat) :
    lane (p.invoice ((p.sheet f).run p.size)) (2*i) =
      lane p.amount i+((List.range 64).map (fees (p.sheet f) i p.size)).sum := by
  let a := p.sheet f
  have sm (j : Nat) (q : j<2*p.w) : lane (a.run p.size).due j≤33554400 := by
    rw [a.dueEq _ (show j<a.m from q)]
    exact a.subSmall _ _
  rw [Packet.invoice,laneAdd,padEven hi,due64 _ rfl hi]
  intro j hj
  have q : j<2*p.w := by omega
  have hs := (halvesSpec sm (by decide) q).2
  have hs' : lane (pad p.lg p.amount) j≤3360000000 :=
    padMax q fun _ u => (amountEq pf h.ok u).2
  exact Nat.lt_of_le_of_lt (Nat.add_le_add hs' hs) (by decide)

theorem shortSum {g : Nat → Nat} (hn : n≤64) (off : ∀ j, j<64 → n≤j → g j=0) :
    ((List.range 64).map g).sum=((List.range n).map g).sum := by
  have aux (k : Nat) (hk : k≤64) (q : n≤k) :
      ((List.range k).map g).sum=((List.range n).map g).sum := by
    induction k with
    | zero => rw [show n=0 by omega]
    | succ k ih =>
      by_cases last : n=k+1
      · rw [last]
      rw [List.range_succ,List.map_append,List.sum_append,ih (by omega) (by omega)]
      simp [off k (by omega) (by omega)]
  exact aux 64 (by decide) hn

def Packet.done (p : Packet) (f : Nat → Nat) := (p.sheet f).run p.size

theorem subtotalEq (pf : Profile p.t) (h : Checked p) (q : Sequence p i n)
    (full : p.active=(p.done f).filled) :
    lane (p.invoice (p.done f)) (2*i) =
      lane p.amount i+((List.range n).map (fees (p.sheet f) i p.size)).sum := by
  rw [Packet.done,invEq pf h q.width]
  apply congrArg
  apply shortSum (by have := q.bound; omega)
  intro j hj away
  apply Tab.unused
  change (p.done f).filled.testBit (64*i+j)=false
  rw [←full]
  exact Bool.eq_false_iff.mpr (fun z => Nat.not_lt_of_ge away ((q.valid _ hj).mp z))

theorem padLive {h x : Nat} (hi : i<2^h) (act : Live x i) : Live (pad h x) (2*i) := by
  intro j hj
  change bit (pad h x) (2*i) j=true
  rw [←laneBit _ _ hj,padEven hi,laneBit _ _ hj]
  exact act j hj

end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

def Exact (p : Packet) (f : Nat → Nat) :=
  ∀ b u, u<2^18 → (f u).testBit b=true → u=eval p.key b 18

def Packet.direct (p : Packet) (q : Nat) := has p.active 18 p.key q

theorem directExact (p : Packet) : Exact p p.direct := by
  intro b u hu h
  exact ((atHas (by decide) hu p.key).mp h).2.symm

variable {p : Packet} {T : Target} {v : View} {row : Row} {i j k n : Nat} {f : Nat → Nat}

theorem faceBound (d : Draw p i T v row) (h : Checked p) (q : Sequence p i n)
    (rates : p.malformed=0) (full : p.active=(p.done f).filled) (same : Exact p f)
    (tab : TableOK p.t T p.cost p.slice p.size) :
    lane (p.invoice (p.done f)) (2*i) ≤ lane p.bound (2*i) := by
  let value := fees (p.sheet f) i p.size
  let bill := (List.range n).map fun j => (p.keyAt i j, value j)
  have length : bill.length=n := by simp [bill]
  have allowed : admissible p.t T p.cost (lane p.amount i) (bill.map Prod.fst) := by
    rw [show bill=(List.range n).map fun j => (p.keyAt i j, value j) by rfl,List.map_map]
    exact q.admitKeys d h
  have entry (r) (hr : r∈bill) : printed p.slice p.size r.1 r.2 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    have lt := List.mem_range.mp hj
    have atKey : (p.done f).filled.testBit (64*i+j)=true := by
      rw [←full]
      exact (q.valid _ (by have := q.bound; omega)).mpr lt
    exact (p.sheet f).inTable (k:=p.size) (same (64*i+j)) atKey
  have z := tab _ bill allowed (by rw [length];exact q.bound) entry
  rw [length,List.map_map] at z
  rw [subtotalEq d.prof h q full,q.thresholdEq rates]
  exact z

theorem faceLocal (d : Draw p i T v row) (alive : Live p.maps.active i)
    (tab : TableOK p.t T p.cost p.slice p.size)
    (same : Exact p f) (ok : p.settle f=0) : False := by
  have agree : ((p.fault ||| p.malformed) ||| ((p.active ^^^ (p.done f).filled) ||| p.finish (p.done f)))=0 := ok
  simp only [Nat.or_eq_zero_iff] at agree
  obtain ⟨⟨a,r⟩,s,e⟩ := agree
  have h := checked a
  obtain ⟨n,q⟩ := lengthOK h.order d.width
  have le := faceBound d h q r (xorMatch s) same tab
  have sm : Small (2*p.w) p.bound := fun _ hi => (limitEq r hi).2
  exact Nat.not_lt_of_ge le (overAt (by have := d.width;omega : 2*i<2*p.w) sm
    (padLive d.width alive) e)

end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

structure Method where
  cap : Nat
  find : Packet → Nat → Nat
  valid : ∀ p, Exact p (find p)

def basic : Method := ⟨11,Packet.direct,directExact⟩

structure Advice where
  route : Nat
  stages : Nat
  cuts : Nat
  tape : Nat
  lg : Nat
  cost : Rates

def Advice.packet (a : Advice) (t : Tables31) (s : Run31) : Packet :=
  ⟨t,packedFolds s a.route a.stages,a.tape,a.lg,a.cost⟩

def Advice.rows (a : Advice) := a.tape >>> (32+3*(32*2^a.lg)+18*(64*2^a.lg))
def Advice.size (a : Advice) := readNat a.tape 0 32
def obligation (t : Tables31) (a : Advice) (T : Target) :=
  TableOK t T a.cost a.rows a.size

-- The raw tape and dictionary are shared at every width. Only internal
-- collection of the planes is tiled. The kernel checks the dictionary identity.
def Advice.subplanes (a : Advice) (start bits n off w : Nat) :=
  Nat.rec (motive:=fun _ => Nat) 0 (fun i z =>
    Nat.lor z (Nat.shiftLeft (readNat a.tape (start+bits*((2^a.lg)*i+off)) (bits*w)) (bits*w*i))) n

def Advice.window (a : Advice) (off w : Nat) : Nat :=
  let labels := a.subplanes 32 32 3 off w
  let faces := a.subplanes (32+3*(32*2^a.lg)) 64 18 off w
  let footer := Nat.lor faces (Nat.shiftLeft a.rows (18*(64*w)))
  let core := Nat.lor labels (Nat.shiftLeft footer (3*(32*w)))
  Bool.rec (Nat.lor a.size (Nat.shiftLeft core 32)) a.tape
    ((Nat.beq off 0) && Nat.beq w (2^a.lg))

def windowLg (m : Method) (a : Advice) := min m.cap a.lg
def span (m : Method) (a : Advice) := 2^windowLg m a
def pieces (m : Method) (a : Advice) := 2^(a.lg-windowLg m a)
def moved (a : Advice) (s : Run31) := packedFolds s a.route a.stages
def tile (m : Method) (t : Tables31) (a : Advice) (s : Run31) (j : Nat) : Packet :=
  let w := span m a
  let off := j*w
  ⟨t,nextPacket31 (moved a s) ⟨32*off⟩,a.window off w,windowLg m a,a.cost⟩

def oneBill (m : Method) (t : Tables31) (a : Advice) (s : Run31) (j : Nat) :=
  let p := tile m t a s j
  ((p.size ^^^ a.size) ||| (p.slice ^^^ a.rows)) ||| p.settle (m.find p)

def routing (m : Method) (a : Advice) (s : Run31) :=
  let u := moved a s
  (u.bad ||| (u.active ^^^ mask31 (32*a.cuts))) ||| (a.cuts-pieces m a*span m a)

def pay (m : Method) (t : Tables31) (a : Advice) (s : Run31) :=
  routing m a s ||| seen (oneBill m t a s) (pieces m a)

theorem seenNone {f : Nat → Nat} {n i : Nat} (ok : seen f n=0) (hi : i<n) : f i=0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.zero_testBit,Bool.eq_false_iff]
  intro y
  have x := (seenAt f n b).mpr ⟨_,hi,y⟩
  rw [ok,Nat.zero_testBit] at x
  contradiction

theorem shiftReadAt {r : Row} {s : State31} {k i off : Nat} (e : off+i=k)
    (h : agreesAt r s k) : agreesAt r (nextPacket31 s ⟨32*off⟩) i := by
  intro c hc j
  have same : col (nextPacket31 s ⟨32*off⟩) c = (col s c >>> (32*off)) := by
    cases c <;> first | rfl | contradiction
  rw [same,Nat.testBit_shiftRight,show 32*off+(32*i+j.val)=32*k+j.val by omega]
  exact h c hc j

theorem shiftActiveAt {s : State31} {k i off : Nat} (e : off+i=k)
    (h : Live s.active k) : Live (nextPacket31 s ⟨32*off⟩).active i := by
  intro j hj
  change (s.active >>> (32*off)).testBit (32*i+j)=true
  rw [Nat.testBit_shiftRight,show 32*off+(32*i+j)=32*k+j by omega]
  exact h j hj

def close (m : Method) (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (s : Run31) :=
  Star.billEnd t b d s ||| pay m t a s

def search (m : Method) (t : Tables31) (b : Size31) (d : Data31) (a : Advice) :=
  close m t b d a (levels31 t d b.levels)

def forest (n : Nat) (m : Method) (t : Tables31) (b : Size31) (d : Data31) (a : Advice) :=
  close m t b d a (fanEnd n t b d)

variable {m : Method} {t : Tables31} {Ω : Family} {b : Size31} {d : Data31} {a : Advice}
    {s : Run31} {i n : Nat}

theorem clear (faces : ∀ T v, Ω T v → Proper T t v → obligation t a T)
    (ok : pay m t a s=0) : Star.Cleared t Ω s := by
  intro row T v seenRow membership h e
  have zero : (moved a s).bad=0 := leftZero (leftZero (leftZero ok))
  have active : Nat.xor (moved a s).active (mask31 (Nat.mul 32 a.cuts))=0 :=
    rightZero (leftZero (leftZero ok))
  have width : a.cuts≤pieces m a*span m a := Nat.le_of_sub_eq_zero (rightZero (leftZero ok))
  obtain ⟨k,live,eq⟩ := exported seenRow (foldTracks s a.route a.stages) zero
  have lt := Nat.lt_of_lt_of_le (inMask active live) width
  let w := span m a
  let j := k/w
  let i := k%w
  have pos : 0<w := Nat.two_pow_pos _
  have jlt : j<pieces m a := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have eqk : j*w+i=k := by dsimp only [j,i];rw [Nat.mul_comm];exact Nat.div_add_mod _ _
  let p := tile m t a s j
  have check : oneBill m t a s j=0 := seenNone (rightZero ok) jlt
  have roweq : p.slice=a.rows := xorMatch (rightZero (leftZero check))
  have sizeeq : p.size=a.size := xorMatch (leftZero (leftZero check))
  have read : Draw p i T v row := ⟨Nat.mod_lt k pos,shiftReadAt eqk eq,h,e⟩
  have due : TableOK p.t T p.cost p.slice p.size := by
    rw [roweq,sizeeq]
    exact faces T v membership h
  exact faceLocal read (shiftActiveAt eqk live) due (m.valid p) (rightZero check)

theorem searchExclusion (atlas : Atlas t Ω)
    (prices : ∀ T v, Ω T v → Proper T t v → Star.Rotation T ∧ Star.PriceOK t T b d)
    (faces : ∀ T v, Ω T v → Proper T t v → obligation t a T)
    (header : ReadyHeader d.root)
    (ok : search m t b d a=0) : ¬ Models t Ω (rawRow d.root) :=
  Star.searchExclusion atlas prices header (leftZero ok) (clear (m:=m) faces (rightZero ok))

theorem forestExclusion (atlas : Atlas t Ω)
    (prices : ∀ T v, Ω T v → Proper T t v → Star.Rotation T ∧ Star.PriceOK t T b d)
    (faces : ∀ T v, Ω T v → Proper T t v → obligation t a T)
    (header : ReadyHeader d.root)
    (ok : forest n m t b d a=0) (hi : i<n) : ¬ Models t Ω (fanRow n d.root i) :=
  Star.forestExclusion atlas prices header (leftZero ok) (clear (m:=m) faces (rightZero ok)) hi

end
end T31.Search.Packed.Wild
