module
public import T31.YSparseLaw
public import T31.RelayExit
public import T31.RelayStamp
public import T31.OptMixed
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Pilot
open Wild Relay
noncomputable section

abbrev Ticket := Nat × Nat

def marks : List Ticket → Nat
 | [] => 0
 | e::l => (4294967295 <<< (64*e.1)) ||| marks l

theorem marked {i : Nat} {l : List Ticket} (ok : bit (marks l) (2*i) 0=true) :
    ∃ e∈l, e.1=i := by
  induction l with
  | nil => simp [marks,bit] at ok
  | cons e l ih =>
    rw [marks,orBit] at ok
    rcases ok with h|h
    · change ((2^32-1 : Nat) <<< (64*e.1)).testBit (32*(2*i)+0)=true at h
      simp only [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨e,by simp,by omega⟩
    · obtain ⟨q,m,r⟩ := ih h
      exact ⟨q,List.mem_cons_of_mem _ m,r⟩

def dead (cuts : Nat) : Advice := ⟨0,0,cuts,0,0,⟨0,0,0⟩⟩
def data (n : Nat) : Data31 := ⟨0,0,0,0,0,n,0⟩
def size (n : Nat) : Size31 := ⟨0,0,0,0,0,0,0,n⟩

structure Offer where
  root : Nat
  nstars : Nat
  stars : Nat
  nfaces : Nat
  faces : Nat
  cost : Rates
  cuts : Nat
  code : Nat
  exits : List Ticket

def offer (b : Size31) (d : Data31) (a : Advice) (code : Nat) (l : List Ticket) : Offer :=
  ⟨d.root,b.entries,d.price,a.size,a.rows,a.cost,a.cuts,code,l⟩

def discharge (t : Tables31) (Ω : Family) (cuts code : Nat) (e : Ticket) :=
  if e.2=0 then ∀ T v, Ω T v → QSub (dead cuts) code e.1 T → False
  else ¬ Models t Ω (rawRow e.2)

def Due (t : Tables31) (Ω : Family) (o : Offer) :=
  ∀ T v, Ω T v → Proper T t v → Star.Rotation T ∧
  Star.PriceOK t T (size o.nstars) (data o.stars) ∧ TableOK t T o.cost o.faces o.nfaces

def Proved (t : Tables31) (o : Offer) :=
  ∀ {Ω : Family}, Atlas t Ω → Due t Ω o → (∀ e∈o.exits, discharge t Ω o.cuts o.code e) →
  ¬Models t Ω (rawRow o.root)

def auditOne (s : State31) (a : Advice) (code : Nat) (e : Ticket) :=
  if e.2=0 then
    union 31 fun j => (((qWord a code j ^^^ rows s j) >>> (32*e.1)) &&& 4294967295)
  else stamp s e.1 ^^^ e.2

def auditAll (s : State31) (a : Advice) (code : Nat) : List Ticket → Nat
  | [] => 0
  | e::l => auditOne s a code e ||| auditAll s a code l

variable {s : Run31} {t : Tables31} {a : Advice} {Ω : Family} {code : Nat} {l : List Ticket}

theorem auditAt {u : State31} {e : Ticket} (m : e∈l) (ok : auditAll u a code l=0) :
    auditOne u a code e=0 := by
  induction l with
  | nil => contradiction
  | cons f l ih =>
    rw [auditAll] at ok
    rcases List.mem_cons.mp m with rfl|q
    · exact leftZero ok
    · exact ih q (rightZero ok)

theorem handles {e : Ticket} (hit : discharge t Ω a.cuts code e)
    (ok : auditOne (Wild.moved a s) a code e=0) : ¬Models t Ω (payload (Wild.moved a s) e.1) := by
  unfold discharge at hit
  unfold auditOne at ok
  by_cases z : e.2=0
  · rw [if_pos z] at ok hit
    rintro ⟨T,v,h,g,d,_⟩
    have inside := contained (a:=a) (s:=s) (k:=e.1) (atSource _ _) g d
    apply hit T v h
    intro x y hx hy bitOn
    apply inside x y hx hy
    rw [presentAt,Bool.or_eq_true]
    left
    change bit (qWord a code x) e.1 y=true at bitOn
    apply Classical.byContradiction
    intro off
    have hbit := (atUnion (n:=31) (by decide)
      (fun j => (((qWord a code j ^^^ rows (Wild.moved a s) j) >>> (32*e.1)) &&& 4294967295)) y).mpr
    have bad : (((qWord a code x ^^^ rows (Wild.moved a s) x) >>> (32*e.1)) &&& (2^32-1)).testBit y=true := by
      unfold bit at bitOn off
      rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
        Nat.testBit_xor,bitOn,Bool.eq_false_iff.mpr off,decide_eq_true (by omega : y<32)]
      rfl
    have hbad := hbit ⟨x,hx,bad⟩
    rw [ok,Nat.zero_testBit] at hbad
    contradiction
  · rw [if_neg z] at ok hit
    rw [link (xorMatch ok)]
    exact hit

def early (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (r s : Run31) (z : Nat) :=
  let p := Memo.packet t a s
  (Star.billEnd t b d r ||| routing (Memo.method a) a s) |||
  (((p.size ^^^ a.size) ||| (p.slice ^^^ a.rows)) |||
   (((p.guard ||| p.overdraw ||| p.edges) ||| p.malformed) ||| Memo.verify p z))
def late (t : Tables31) (a : Advice) (s : Run31) (z mark : Nat) :=
  let p := Memo.packet t a s
  (p.conflict ||| p.reject) ||| SparseFee.amount t a s z mark

theorem pays (b : Size31) (d : Data31) (r : Run31) (z mark : Nat)
    (u : early t b d a r s z=0) (v : late t a s z mark=0) :
    Star.billEnd t b d r ||| payExcept (Memo.method a) t a s (fun _ => mark)=0 := by
  let m := Memo.method a
  let p := Memo.packet t a s
  have np : pieces m a=1 := by simp [pieces,m,Memo.method,windowLg]
  have active : (Wild.moved a s).active=mask31 (32*a.cuts) :=
    xorMatch (rightZero (leftZero (rightZero (leftZero u))))
  have act : p.maps.active=mask31 (32*a.cuts) := by
    change (Wild.moved a s).active >>> (32*(0*span m a))=_
    simpa using active
  have vv : Memo.settle p (Memo.bus p z) (Memo.funds p z) (mask31 (32*a.cuts)) mark=0 := by
    have vv := rightZero v
    simp only [SparseFee.amount,SparseFee.budget,SparseFee.bookEq,Rise.queryEq] at vv
    exact vv
  obtain ⟨h,f⟩ := Memo.agree (p:=p) (z:=z) (rightZero (rightZero (rightZero u)))
  rw [h,f,←act] at vv
  have single : oneExcept m t a s (fun _ => mark) 0=0 := by
    apply Nat.or_eq_zero_iff.mpr
    refine ⟨leftZero (rightZero u),?_⟩
    change ((p.fault ||| p.malformed) ||| Memo.settle p p.corrected p.amount p.maps.active mark)=0
    apply Nat.or_eq_zero_iff.mpr
    refine ⟨?_,vv⟩
    simp only [early,Nat.or_eq_zero_iff] at u
    obtain ⟨_,_,⟨⟨⟨g,f⟩,e⟩,limit⟩,_⟩ := u
    obtain ⟨c,r⟩ := Nat.or_eq_zero_iff.mp (leftZero v)
    simp only [Packet.fault,Nat.or_eq_zero_iff]
    exact ⟨⟨⟨⟨⟨g,f⟩,r⟩,e⟩,c⟩,limit⟩
  apply Nat.or_eq_zero_iff.mpr
  refine ⟨leftZero (leftZero u),?_⟩
  change payExcept m t a s _=0
  unfold payExcept
  rw [np]
  exact Nat.or_eq_zero_iff.mpr ⟨rightZero (leftZero u),Nat.or_eq_zero_iff.mpr
    ⟨(rfl : (0:Nat)=0),single⟩⟩

def side (t : Tables31) (b : Size31) (d : Data31) := recoverSide t (start31 d) b.levels
def first (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (z code : Nat) (l : List Ticket) :=
  let s := side t b d
  early t b d a (runFrom t (start31 d) b.levels) s z ||| auditAll (Wild.moved a s) a code l
def second (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (z : Nat) (l : List Ticket) :=
  late t a (side t b d) z (marks l)

theorem accepted (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (z code : Nat)
    (l : List Ticket) (ready : ReadyHeader d.root)
    (u : first t b d a z code l=0) (v : second t b d a z l=0) :
    Proved t (offer b d a code l) := by
  intro Ω atlas due exits
  let s := side t b d
  have ok := pays (s:=s) (t:=t) (a:=a) b d (runFrom t (start31 d) b.levels) z (marks l) (leftZero u) v
  apply searchParent (m:=Memo.method a) (a:=a) (b:=b) (d:=d) (out:=fun _ => marks l)
    atlas (fun T v h r => ⟨(due T v h r).1,(due T v h r).2.1⟩)
    (fun T v h r => (due T v h r).2.2) ready ok
  intro k exit
  have width : a.cuts≤pieces (Memo.method a) a*span (Memo.method a) a :=
    Nat.le_of_sub_eq_zero (rightZero (rightZero (leftZero (leftZero u))))
  rw [show pieces (Memo.method a) a=1 by simp [pieces,Memo.method,windowLg],Nat.one_mul] at width
  have mark := exit.2
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le exit.1 width)] at mark
  obtain ⟨e,m,rfl⟩ := marked mark
  exact handles (s:=s) (a:=a) (exits e m) (auditAt m (rightZero u))

end
end T31.Search.Packed.Pilot
