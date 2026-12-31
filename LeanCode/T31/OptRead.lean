module
meta import T31Reader
public import T31.StarExclusion

@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

abbrev Bus := Nat → Nat
def eval (x : Bus) (b : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => eval x b k + (if (x k).testBit b then 2^k else 0)

def lit (a u j : Nat) := if u.testBit j then a else 0
def piBit (x i j : Nat) := x.testBit (64*i+j)
def top (w : Nat) := mask31 (64*w)
def neg (a x : Nat) := a ^^^ x

variable {b n i j w k a u v h x y : Nat} {s t : Bus}
theorem hiBit (hi : i<w) (hj : j<64) : (top w).testBit (64*i+j)=true := by
  change ((1 <<< (64*w))-1 : Nat).testBit (64*i+j)=true
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)
theorem negBit (act : a.testBit b=true) (x : Nat) : (neg a x).testBit b= !x.testBit b := by
  rw [neg,Nat.testBit_xor,act]
  cases x.testBit b <;> decide

theorem upper (s : Bus) (b n : Nat) : eval s b n < 2^n := by
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    rw [eval,Nat.pow_succ]
    split <;> omega

theorem atBit (s : Bus) (b : Nat) (lt : j<n) :
    (eval s b n).testBit j=(s j).testBit b := by
  induction n with
  | zero => omega
  | succ n ih =>
    have sm := upper s b n
    rw [eval,Nat.add_comm]
    have eq (m : Nat) := Nat.testBit_two_pow_mul_add m sm j
    split
    next on =>
      have t := eq 1
      rw [Nat.mul_one] at t
      rw [t]
      split
      · exact ih (by omega)
      · rw [show j=n by omega,on,Nat.sub_self]
        rfl
    next off =>
      rw [Nat.zero_add]
      by_cases q : j<n
      · exact ih q
      rw [show j=n by omega,Nat.testBit_lt_two_pow sm,Bool.eq_false_iff.mpr off]

theorem sameBits (lt : x<2^n) (ht : y<2^n) :
    x=y ↔ ∀ j, j<n → x.testBit j=y.testBit j := by
  refine ⟨fun h j _ => by rw [h],?_⟩
  intro p
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases q : j<n
  · exact p j q
  have u : 2^n ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt u),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ht u)]

theorem evalEq (s : Bus) (lt : x<2^n) (p : ∀ j, j<n → (s j).testBit b=x.testBit j) :
    eval s b n=x := (sameBits (upper s b n) lt).mpr fun j hj => (atBit s b hj).trans (p j hj)

theorem atLit (act : a.testBit b=true) (x j : Nat) : (lit a x j).testBit b=x.testBit j := by
  unfold lit
  cases h : x.testBit j <;> simp [h,act]

def union (n : Nat) (f : Nat → Nat) := Nat.rec (motive:=fun _ => Nat) 0 (fun k a => Nat.lor a (f k)) n

theorem atUnion (p : n≤64) (f : Nat → Nat) (b : Nat) :
    (union n f).testBit b=true ↔ ∃ k, k<n ∧ (f k).testBit b=true := by
  induction n with
  | zero => change (0:Nat).testBit b=true ↔ _;simp
  | succ n ih =>
    change (union n f ||| f n).testBit b=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih (by omega)]
    constructor
    · rintro (⟨k,hk,h⟩|h)
      · exact ⟨k,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨k,hk,h⟩
      by_cases q : k=n
      · exact .inr (q ▸ h)
      · exact .inl ⟨k,by omega,h⟩

def eqMask (a n : Nat) (s t : Bus) :=
  cut a (union n (fun j => s j ^^^ t j))
def has (a n : Nat) (s : Bus) (v : Nat) := eqMask a n s (lit a v)
theorem cmp (p : n≤64) (s t : Bus) :
    (eqMask a n s t).testBit b=true ↔ a.testBit b=true ∧ eval s b n=eval t b n := by
  have cutE (x y : Nat) : (cut x y).testBit b=true ↔ x.testBit b=true ∧ y.testBit b=false := by
    simpa [bit] using cutBit x y 0 b
  rw [eqMask,cutE,sameBits (upper s b n) (upper t b n),Bool.eq_false_iff,Ne,atUnion p]
  apply and_congr_right
  intro _
  constructor
  · intro no j hj
    rw [atBit _ _ hj,atBit _ _ hj]
    apply Classical.byContradiction
    intro ne
    apply no
    refine ⟨j,hj,?_⟩
    rw [Nat.testBit_xor]
    cases q : (s j).testBit b <;> cases r : (t j).testBit b <;> simp_all
  · rintro ok ⟨j,hj,y⟩
    have e := ok _ hj
    rw [atBit _ _ hj,atBit _ _ hj] at e
    rw [Nat.testBit_xor,e,Bool.xor_self] at y
    contradiction

theorem atHas (p : n≤64) (hv : v<2^n) (s : Bus) :
    (has a n s v).testBit b=true ↔ a.testBit b=true ∧ eval s b n=v := by
  rw [has,cmp p]
  apply and_congr_right
  intro act
  rw [evalEq _ hv (fun j _ => atLit act v j)]
end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

variable {a b n x y z : Nat} {s t : Bus}
def less (a : Nat) (s t : Bus) : Nat → Nat
 | 0 => 0
 | k+1 => (neg a (s k) &&& t k) ||| (less a s t k &&& neg a (s k ^^^ t k))

theorem below (act : a.testBit b=true) (s t : Bus) (n : Nat) :
    (less a s t n).testBit b=true ↔ eval s b n<eval t b n := by
  induction n with
  | zero => simp [less,eval]
  | succ k ih =>
    have h := upper s b k
    have r := upper t b k
    rw [less,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,negBit act,negBit act,
      Nat.testBit_xor,Bool.or_eq_true,Bool.and_eq_true_iff,Bool.and_eq_true_iff,ih,eval,eval]
    cases (s k).testBit b <;> cases (t k).testBit b <;> simp <;> omega

def choose (m : Nat) (s t : Bus) : Bus := fun j => mux m (s j) (t j)
theorem evalChoose (m : Nat) (s t : Bus) (b n : Nat) :
    eval (choose m s t) b n = if m.testBit b then eval s b n else eval t b n := by
  apply evalEq _ (by split <;> apply upper)
  intro j hj
  have eq := muxBit m (s j) (t j) 0 b
  simp only [bit,Nat.mul_zero,Nat.zero_add] at eq
  rw [choose,eq]
  cases m.testBit b <;> simp [atBit _ _ hj]

def bottom (a n : Nat) (s t : Bus) := choose (less a s t n) s t
def upperOf (a n : Nat) (s t : Bus) := choose (less a s t n) t s
theorem evalMin (act : a.testBit b=true) (s t : Bus) (n : Nat) :
    eval (bottom a n s t) b n=min (eval s b n) (eval t b n) := by
  rw [bottom,evalChoose]
  simp only [below act]
  split <;> omega
theorem evalMax (act : a.testBit b=true) (s t : Bus) (n : Nat) :
    eval (upperOf a n s t) b n=max (eval s b n) (eval t b n) := by
  rw [upperOf,evalChoose]
  simp only [below act]
  split <;> omega

structure Three (α : Type) where
  x : α
  y : α
  z : α
def read (r : Three Bus) (b n : Nat) : Three Nat :=
  ⟨eval r.x b n,eval r.y b n,eval r.z b n⟩
def Three.get {α : Type} (r : Three α) (j : Nat) :=
  if j=0 then r.x else if j=1 then r.y else r.z
def Three.map {α β : Type} (f : α → β) (r : Three α) : Three β :=
  ⟨f r.x,f r.y,f r.z⟩

def sort (p : Three Nat) : Three Nat :=
  let u := min p.x p.y
  let v := max p.x p.y
  let w := min v p.z
  ⟨min u w,max u w,max v p.z⟩
def sorted (a n : Nat) (p : Three Bus) : Three Bus :=
  let u := bottom a n p.x p.y
  let v := upperOf a n p.x p.y
  let w := bottom a n v p.z
  ⟨bottom a n u w,upperOf a n u w,upperOf a n v p.z⟩

theorem readAt (p : Three Bus) (b n j : Nat) :
    eval (p.get j) b n=(read p b n).get j := by unfold Three.get;split <;> first | rfl | split <;> rfl
theorem evalSort (act : a.testBit b=true) (p : Three Bus) (n : Nat) :
    read (sorted a n p) b n = sort (read p b n) := by
  simp only [read,sorted,evalMin act,evalMax act,sort]

def glue (n : Nat) (s t : Bus) : Bus := fun j => if j<n then s j else t (j-n)
theorem evalGlue (s t : Bus) (b n k : Nat) :
    eval (glue n s t) b (n+k) = eval s b n + 2^n*eval t b k := by
  induction k with
  | zero =>
    rw [eval,Nat.mul_zero,Nat.add_zero,Nat.add_zero]
    apply evalEq _ (upper _ _ _)
    intro j hj
    rw [atBit _ _ hj,glue,if_pos hj]
  | succ k ih =>
    rw [←Nat.add_assoc,eval,ih,show glue n s t (n+k)=t k by rw [glue,if_neg (by omega),Nat.add_sub_cancel_left],eval,
      Nat.mul_add,Nat.add_assoc,Nat.pow_add]
    split <;> simp

def join3 (n : Nat) (p : Three Bus) := glue n p.x (glue n p.y p.z)
def rank (n : Nat) (p : Three Nat) := p.x+2^n*(p.y+2^n*p.z)
theorem evalJoin (p : Three Bus) (b n : Nat) :
    eval (join3 n p) b (n+(n+n))=rank n (read p b n) := by
  rw [join3,evalGlue,evalGlue]
  rfl
end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

open T31.Net

-- Costs are common to a class. Bits 0..767 of rates are the old four rows.
-- The 8 row, if present, follows in bits 768..959. No per-map fee is trusted.
structure Rates where
  rates : Nat
  base : Nat
  stride : Nat

def readNat (x b n : Nat) := Nat.land (Nat.shiftRight x b) (mask31 n)

theorem readEq (x b n : Nat) : readNat x b n=field x b n := by
  change (x >>> b) &&& ((1 <<< n)-1) = _
  rw [Nat.shiftLeft_eq,Nat.one_mul];rfl

theorem readSmall (x b n : Nat) : readNat x b n<2^n := by
  rw [readEq,field,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem topEq (w : Nat) : top w=2^(64*w)-1 := by
  change (1 <<< (64*w))-1=_
  rw [Nat.shiftLeft_eq,Nat.one_mul]

theorem topLow (w : Nat) {b : Nat} (h : 64*w≤b) : (top w).testBit b=false := by
  rw [topEq,Nat.testBit_two_pow_sub_one,decide_eq_false (by omega)]

def stretch (h x : Nat) :=
  let v := widen31 h (mask31 (Nat.shiftLeft 64 h)) x
  v ||| (v <<< 32)

theorem stretchBit {h i j x : Nat} {u : Bool} (fx : FitsWord (2^h) x) (hi : i<2^h) (hj : j<64)
    (all : ∀ b, b<32 → bit x i b=u) :
    (stretch h x).testBit (64*i+j)=u := by
  let v := widen31 h (mask31 (Nat.shiftLeft 64 h)) x
  have b (i : Nat) (hi : i<2^h) (j : Nat) (hj : j<64) :
      v.testBit (64*i+j)=(decide (j<32) && bit x i j) :=
    wideExp h x fx i hi j hj
  change (v ||| (v <<< 32)).testBit _=_
  rw [Nat.testBit_or,b i hi j hj,Nat.testBit_shiftLeft]
  by_cases q : j<32
  · rw [decide_eq_true q,Bool.true_and,all j q]
    cases i with
    | zero => rw [Nat.mul_zero,Nat.zero_add,decide_eq_false (by omega),Bool.false_and,Bool.or_false]
    | succ i =>
      rw [show 64*(i+1)+j-32=64*i+(j+32) by omega,b i (by omega) _ (by omega),
          decide_eq_false (by omega : ¬ j+32<32),Bool.false_and,Bool.and_false,Bool.or_false]
  · rw [decide_eq_false q,Bool.false_and,Bool.false_or,decide_eq_true (by omega),Bool.true_and,
        show 64*i+j-32=64*i+(j-32) by omega,b i hi _ (by omega),decide_eq_true (by omega),
        Bool.true_and,all _ (by omega)]
def repeatAt (h x u : Nat) :=
  let v := widen31 h (mask31 (Nat.shiftLeft 64 h)) (x &&& Words.rep (2^h))
  Nat.mul (Nat.land (top (2^h) / 18446744073709551615) (Nat.shiftRight v u)) 18446744073709551615

theorem repeated {h i j : Nat} (hi : i<2^h) (hj : j<64) (x u : Nat) (hu : u<32) :
    (repeatAt h x u).testBit (64*i+j)=bit x i u := by
  let v := x &&& Words.rep (2^h)
  let z := widen31 h (mask31 (Nat.shiftLeft 64 h)) v
  have sm : FitsWord (2^h) v := fitRight _ (repeatSmall _ (by decide : 4294967295<4294967296))
  have sp : Sparse (units (2^h)) := by
    intro l b hb lt
    rw [unitsBit _ _ _ lt,decide_eq_false (show ¬b=0 by omega),Bool.and_false]
  have yes : (units (2^h)).testBit (64*i)=true := by simpa [hi] using unitsBit (2^h) i 0 (by decide)
  rw [repeatAt,topEq]
  change ((units (2^h) &&& (z >>> u)) * (2^64-1)).testBit (64*i+j)=_
  rw [spreadBits (sparseMask sp _) (by decide) i j hj,decide_eq_true hj,Bool.and_true,
    Nat.testBit_and,yes,Bool.true_and,Nat.testBit_shiftRight,Nat.add_comm u,
    show z.testBit (64*i+u) = _ from wideExp h v sm i hi u (by omega),
    decide_eq_true hu,Bool.true_and]
  rw [show v=x &&& Words.rep (2^h) from rfl,Nat.testBit_and,
    show (Words.rep (2^h)).testBit (32*i+u)=true from inWidth hi _ hu,Bool.and_true]
  rfl

structure Packet where
  t : Tables31
  maps : State31
  tape : Nat
  lg : Nat
  cost : Rates

namespace Packet
variable (p : Packet)
def w := 2^p.lg
def U := ones31 p.w
def all := top p.w
def status (k : Nat) := readNat p.tape (32+k*(32*p.w)) (32*p.w)
def start := 32+3*(32*p.w)
def id (c : Nat) : Bus := fun j => readNat p.tape (p.start+(5*c+j)*(64*p.w)) (64*p.w)
def ids : Three Bus := ⟨p.id 0,p.id 1,p.id 2⟩
def exchange (c : Nat) := readNat p.tape (p.start+(15+c)*(64*p.w)) (64*p.w)
def slice := p.tape >>> (p.start+18*(64*p.w))
def size := readNat p.tape 0 32
def active := union 15 (fun j => readNat p.tape (p.start+j*(64*p.w)) (64*p.w))
def mask (i j : Nat) := p.active.testBit (64*i+j)
def names (i j : Nat) := read p.ids (64*i+j) 5
def tri (i j c : Nat) := eval (p.id c) (64*i+j) 5
theorem statusFits (k : Nat) : FitsWord p.w (p.status k) := readSmall _ _ _
theorem valid (i j : Nat) (hi : i<p.w) (hj : j<64) : p.all.testBit (64*i+j)=true :=
  hiBit hi hj
theorem triEq (i j c : Nat) (hc : c<3) : p.tri i j c = (p.names i j).get c := by
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;> rfl
end Packet
end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

variable {p : Packet} {T : Target} {v : View} {row : Row} {i j k h g : Nat}

structure Draw (p : Packet) (i : Nat) (T : Target) (v : View) (row : Row) : Prop where
  width : i<p.w
  read : agreesAt row p.maps i
  proper : Proper T p.t v
  enc : Encoded p.t row v

namespace Packet
variable (p : Packet)
def labels : Nat → Nat
 | 0 => p.maps.l4
 | 1 => p.maps.l5
 | 2 => p.maps.l6
 | 3 => p.maps.l7
 | _ => p.U*p.t.d8
def known := union 5 p.labels
def unknown := cut (Words.low p.w) p.known
def sizeOf (g : Nat) := count p.w (p.labels g)
def total (g : Nat) := p.U * classCount p.t (g+4)
def spare (g : Nat) := over p.w (p.total g) (p.sizeOf g)
def deficit (g : Nat) := over p.w (p.sizeOf g) (p.total g)
def remaining (g : Nat) := p.total g - (p.sizeOf g &&& flip p.w (p.deficit g))
end Packet
namespace Draw
variable (p0 : Draw p i T v row)
include p0
theorem prof : Profile p.t := p0.proper.profile.prof

theorem rowRead (hj : j<31) (hh : h<31) :
    bit (rows p.maps j) i h=true ↔ v.dart j h := by
  have keepQ : ∀ q : Fin 31, keep (qCol q.val)=true := by decide +kernel
  have eq := p0.read (qCol j) (keepQ ⟨j,hj⟩) ⟨h,by omega⟩
  rw [rows,if_pos hj,p0.enc.rows,and_iff_right hj,and_iff_right hh]
  exact ⟨fun z => ⟨by omega,eq.trans z⟩,fun ⟨_,z⟩ => eq.symm.trans z⟩

theorem adjRead (hj : j<31) (hh : h<31) :
    bit (adj p.w p.maps j) i h=true ↔ v.adj j h := by
  have eq := transpose p0.width (show j<32 by omega) (show h<32 by omega) (rows p.maps)
  change bit (revs p.w p.maps j) i h=bit (rows p.maps h) i j at eq
  rw [adj,orBit,eq,p0.rowRead hj hh,p0.rowRead hh hj]
  rfl

theorem knownRead (hj : j<32) (hg : g<5) :
    bit (p.labels g) i j=true ↔ v.lab j=g+4 := by
  rw [p0.enc.labels _ _ (by omega)]
  have l (d : Col) (k : keep d=true) :
      bit (col p.maps d) i j=true ↔ test (row d) j :=
    let eq := p0.read d k ⟨j,hj⟩
    ⟨fun z => ⟨hj,eq.trans z⟩,fun ⟨_,z⟩ => eq.symm.trans z⟩
  rcases (show g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact l .l4 rfl
  · exact l .l5 rfl
  · exact l .l6 rfl
  · exact l .l7 rfl
  · have sm := p0.prof.single
    change bit (ones31 p.w*p.t.d8) i j=true ↔ j=0 ∧ p.t.d8=1
    rw [repeatBit p0.width hj (by omega)]
    rcases (show p.t.d8=0 ∨ p.t.d8=1 by omega) with q|q
    · simp [q]
    · rw [q,show (1:Nat)=2^0 by rfl,Nat.testBit_two_pow]
      simp [eq_comm]

theorem isKnown (hj : j<32) : bit p.known i j=true ↔ v.lab j≠0 := by
  have e : bit p.known i j=true ↔ ∃ k, k<5 ∧ bit (p.labels k) i j=true :=
    atUnion (by decide : 5≤64) _ _
  rw [e]
  constructor
  · rintro ⟨k,hk,t⟩
    have := (p0.knownRead hj hk).mp t
    omega
  · intro l
    have m := p0.proper.occ j l
    have h := p0.proper.real.exactLab m l
    have z := T.degrees _ (Nat.lt_of_lt_of_le m p0.proper.real.size)
    exact ⟨v.lab j-4,by omega,(p0.knownRead hj (by omega)).mpr (by omega)⟩
theorem isUnknown (hj : j<31) : bit p.unknown i j=true ↔ v.lab j=0 := by
  have h : bit (Words.low p.w) i j=true :=
    (Words.low_bit p0.width (by omega : j<32)).trans (decide_eq_true hj)
  rw [Packet.unknown,cutBit,and_iff_right h,Bool.eq_false_iff,Ne,p0.isKnown (by omega)]
  omega
end Draw
end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

open T31.Net
variable {a b x y k i j w n : Nat} {s : Bus} {p : Packet}

theorem keepBit (ok : cut x y=0) (hit : x.testBit b=true) : y.testBit b=true := by
  by_cases q : y.testBit b=true
  · exact q
  have wrong : (cut x y).testBit b=true := by
    simp [cut,Nat.testBit_xor,Nat.testBit_or,hit,Bool.eq_false_iff.mpr q]
  rw [ok,Nat.zero_testBit] at wrong
  contradiction

theorem forbid (ok : x &&& y=0) (hit : x.testBit b=true) : y.testBit b=false := by
  have p := congrArg (fun z : Nat => z.testBit b) ok
  simpa only [Nat.testBit_and,hit,Bool.true_and,Nat.zero_testBit] using p

def strip (w k : Nat) := (top w / 18446744073709551615)*(2^k-1)
theorem stripBit (hi : i<w) (hj : j<64) (hk : k≤64) :
    (strip w k).testBit (64*i+j)=decide (j<k) := by
  have m : Sparse (units w) := by
    intro l b hb lt
    rw [unitsBit _ _ _ lt,decide_eq_false (show ¬b=0 by omega),Bool.and_false]
  rw [strip,topEq,show 64=2*32 by rfl]
  change (units w*(2^k-1)).testBit (64*i+j)=_
  have g : (units w).testBit (64*i) = true := by simpa [hi] using unitsBit w i 0 (by decide)
  rw [spreadBits m hk i j hj,g,Bool.true_and]

theorem readShift (s : Bus) (b d n : Nat) :
    eval (fun j => s j >>> d) b n = eval s (b+d) n := by
  apply evalEq _ (upper _ _ _)
  intro j hj
  rw [Nat.testBit_shiftRight,Nat.add_comm,atBit s _ hj]

theorem prefixCount {f : Nat → Bool} (mx : Nat)
    (low : ∀ j, j+1<mx → f (j+1)=true → f j=true) :
    ∃ n, n≤mx ∧ ∀ j, j<mx → (f j=true ↔ j<n) := by
  induction mx with
  | zero => exact ⟨0,by omega,by intros;omega⟩
  | succ m ih =>
    obtain ⟨n,ln,a⟩ := ih (fun j hj => low j (by omega))
    cases e : f m with
    | false =>
      refine ⟨n,by omega,?_⟩
      intro j hj
      by_cases q : j=m
      · rw [q,e]
        simp;omega
      exact a j (by omega)
    | true =>
      have q : n=m := by
        cases m with
        | zero => omega
        | succ m => have := (a _ (Nat.lt_succ_self m)).mp (low m (by omega) e); omega
      refine ⟨m+1,by omega,?_⟩
      intro j hj
      by_cases r : j=m
      · rw [r,e];simp
      rw [a j (by omega)]
      omega

namespace Packet
variable (p : Packet)
def order := sorted p.all 5 p.ids
def seq := join3 5 p.order
def following := (p.active >>> 1) &&& strip p.w 63
def reject :=
  cut p.active (strip p.w 58) ||| cut p.following p.active |||
  cut p.active (less p.all p.order.x p.order.y 5 &&& less p.all p.order.y p.order.z 5) |||
  cut p.following (less p.all p.seq (fun j => p.seq j >>> 1) 15)
end Packet

def ordered (t : Three Nat) := (sort t).x<(sort t).y ∧ (sort t).y<(sort t).z

structure Sequence (p : Packet) (i n : Nat) : Prop where
  width : i<p.w
  bound : n≤58
  valid : ∀ j, j<64 → (p.mask i j=true ↔ j<n)
  nodup : ∀ j, j<n → ordered (p.names i j)
  increasing : ∀ j, j+1<n → rank 5 (sort (p.names i j)) < rank 5 (sort (p.names i (j+1)))

theorem lengthOK (ok : p.reject=0) (hi : i<p.w) : ∃ n, Sequence p i n := by
  have bound : cut p.active (strip p.w 58)=0 := leftZero (leftZero (leftZero ok))
  have before : cut p.following p.active=0 := rightZero (leftZero (leftZero ok))
  have next (j : Nat) (hj : j+1<64) (m : p.mask i (j+1)=true) :
      p.following.testBit (64*i+j)=true := by
    rw [Packet.following,Nat.testBit_and,stripBit hi (by omega) (by decide),
      decide_eq_true (by omega),Bool.and_true,Nat.testBit_shiftRight,
      show 1+(64*i+j)=64*i+(j+1) by omega]
    exact m
  have lim (j : Nat) (hj : j<64) (m : p.mask i j=true) : j<58 := by
    have q := keepBit (b:=64*i+j) bound m
    rw [stripBit hi hj (by decide),decide_eq_true_eq] at q
    exact q
  obtain ⟨n,le,h⟩ := prefixCount (f:=p.mask i) 64 (fun j hj v => keepBit before (next j hj v))
  have hn : n≤58 := by
    by_cases q : 58<n
    · have := lim 58 (by decide) ((h 58 (by decide)).mpr q)
      omega
    omega
  refine ⟨n,hi,hn,h,?_,?_⟩
  · intro j hj
    have u := p.valid i j hi (by omega)
    have z := keepBit (b:=64*i+j) (rightZero (leftZero ok)) ((h j (by omega)).mpr hj)
    rw [Nat.testBit_and,Bool.and_eq_true_iff,below u,below u] at z
    unfold ordered Packet.names
    rw [←evalSort u]
    exact z
  · intro j hj
    have u := p.valid i j hi (by omega)
    have v := p.valid i (j+1) hi (by omega)
    have z := keepBit (rightZero ok) (next j (by omega) ((h _ (by omega)).mpr hj))
    rw [below u,readShift,show 64*i+j+1=64*i+(j+1) by omega] at z
    unfold Packet.names
    rw [←evalSort u,←evalSort v,←evalJoin,←evalJoin]
    exact z
end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

def contains (f : Three Nat) (k : Nat) := f.x=k ∨ f.y=k ∨ f.z=k
def triangle (T : Target) (f : Three Nat) : Prop :=
  ordered f ∧ (∀ x, contains f x → x<31) ∧
  ∀ x y, contains f x → contains f y → x≠y → T.adj x y

namespace Packet
variable (p : Packet)
def uses (x : Nat) := has p.active 5 p.ids.x x ||| has p.active 5 p.ids.y x ||| has p.active 5 p.ids.z x
def present (x y : Nat) := repeatAt p.lg (adj p.w p.maps x) y
def missing := union 31 fun x => union x fun y =>
  cut (p.uses x &&& p.uses y) (p.present x y)
def edges := p.uses 31 ||| p.missing
end Packet

variable {p : Packet} {T : Target} {v : View} {row : Row} {i j k x y n : Nat}
theorem atUses (h : x<32) (s : p.mask i j=true) :
    (p.uses x).testBit (64*i+j)=true ↔ contains (p.names i j) x := by
  have act : p.active.testBit (64*i+j)=true := s
  simp only [Packet.uses,Nat.testBit_or,Bool.or_eq_true,atHas (by decide : 5≤64) (n:=5) h,
    act,true_and,Packet.names,read,contains,or_assoc]

namespace Sequence
variable (q : Sequence p i n)
include q
theorem indices (ok : p.edges=0) (hj : j<n) (hx : contains (p.names i j) x) : x<31 := by
  have lt : x<32 := by
    rcases hx with h|h|h
    · rw [←h];exact upper _ _ 5
    · rw [←h];exact upper _ _ 5
    · rw [←h];exact upper _ _ 5
  by_cases high : x=31
  · have m := (atUses lt ((q.valid j (by have := q.bound;omega)).mpr hj)).mpr hx
    rw [high,leftZero ok,Nat.zero_testBit] at m
    contradiction
  omega

theorem pair (ok : p.edges=0) (d : Draw p i T v row) (hj : j<n)
    (hx : contains (p.names i j) x) (hy : contains (p.names i j) y) (lt : y<x) : T.adj x y := by
  have u := q.indices ok hj hx
  have h := q.bound
  have act := (q.valid j (by omega)).mpr hj
  have a := (atUses (by omega : x<32) act).mpr hx
  have b := (atUses (by omega : y<32) act).mpr hy
  have fail : (p.missing).testBit (64*i+j) ≠ true := by
    rw [rightZero ok,Nat.zero_testBit];decide
  rw [Ne,Packet.missing,atUnion (by decide)] at fail
  have z : (p.present x y).testBit (64*i+j)=true := by
    by_cases v : (p.present x y).testBit (64*i+j)=true
    · exact v
    apply False.elim
    apply fail
    refine ⟨x,u,(atUnion (by omega) _ _).mpr ⟨y,lt,?_⟩⟩
    rw [cut,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,a,b,Bool.eq_false_iff.mpr v]
    rfl
  change (repeatAt p.lg (adj p.w p.maps x) y).testBit _=true at z
  rw [repeated d.width (by omega) _ _ (by omega),d.adjRead u (by omega)] at z
  exact d.proper.real.adj z

theorem triangleAt (ok : p.edges=0) (d : Draw p i T v row) (hj : j<n) :
    triangle T (p.names i j) := by
  refine ⟨q.nodup j hj,fun x => q.indices ok hj,?_⟩
  intro x y hx hy ne
  rcases Nat.lt_or_gt_of_ne ne with a|a
  · exact T.sym (q.pair ok d hj hy hx a)
  exact q.pair ok d hj hx hy a

theorem rankLT (lt : j<k) (hk : k<n) :
    rank 5 (sort (p.names i j)) < rank 5 (sort (p.names i k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases a : j=k
    · rw [a];exact q.increasing _ hk
    exact Nat.lt_trans (ih (by omega) (by omega)) (q.increasing _ hk)
end Sequence
end
end T31.Search.Packed.Wild
