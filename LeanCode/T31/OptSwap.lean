module
meta import T31Reader
public import T31.OptSource

@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

variable {p : Packet} {i j k w c : Nat}

-- Offsets 0..56 read 1..57 slots to the right, and 57..113 to the left.
def legal (j k : Nat) : Prop := if k<57 then j+(k+1)<64 else k-56≤j
def other (j k : Nat) := if k<57 then j+(k+1) else j-(k-56)
def rev (k : Nat) := if k<57 then k+57 else k-57
def slide (k x : Nat) : Nat := Bool.rec (Nat.shiftLeft x (Nat.sub k 56)) (Nat.shiftRight x (Nat.add k 1)) (Nat.ble k 56)
def pull (w k x : Nat) :=
  if k<57 then (x >>> (k+1)) &&& strip w (64-(k+1))
  else (x <<< (k-56)) &&& cut (top w) (strip w (k-56))

theorem reverseEq (hj : j<64) (hk : k<114) (h : legal j k) :
    other j k<64 ∧ rev k<114 ∧ legal (other j k) (rev k) ∧ other (other j k) (rev k)=j := by
  unfold legal at *
  unfold other rev
  by_cases q : k<57
  · simp only [if_pos q,if_neg (by omega : ¬k+57<57)] at *;omega
  · simp only [if_neg q,if_pos (by omega : k-57<57)] at *;omega

theorem pullAt (hi : i<w) (hj : j<64) (hk : k<114) (x : Nat) :
    (pull w k x).testBit (64*i+j)=true ↔ legal j k ∧ x.testBit (64*i+other j k)=true := by
  unfold pull legal other
  split
  · rw [Nat.testBit_and,stripBit hi hj (by omega),Nat.testBit_shiftRight,Bool.and_eq_true,
      decide_eq_true_eq,show k+1+(64*i+j)=64*i+(j+(k+1)) by omega]
    exact ⟨fun h => ⟨by omega,h.1⟩,fun h => ⟨h.2,by omega⟩⟩
  · rw [Nat.testBit_and,clearBit,hiBit hi hj,stripBit hi hj (by omega),Nat.testBit_shiftLeft]
    by_cases q : k-56≤j
    · rw [decide_eq_true (by omega : 64*i+j≥k-56),decide_eq_false (by omega : ¬ j<k-56),
        show 64*i+j-(k-56)=64*i+(j-(k-56)) by omega];simp [q]
    · rw [decide_eq_true (by omega : j<k-56)];simp [q]

theorem slideAt (b j k x : Nat) (h : legal j k) :
    (slide k x).testBit (64*b+j)=x.testBit (64*b+other j k) := by
  unfold legal at h
  unfold slide other
  split
  next q =>
    have le : k.ble 56=true := Nat.ble_eq.mpr (by omega)
    rw [le]
    change (x >>> (k+1)).testBit _=_
    rw [Nat.testBit_shiftRight,show k+1+(64*b+j)=64*b+(j+(k+1)) by omega]
  next q =>
    rw [if_neg q] at h
    have le : k.ble 56=false := Bool.eq_false_iff.mpr (fun z => by have := Nat.ble_eq.mp z;omega)
    rw [le]
    change (x <<< (k-56)).testBit _=_
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,show 64*b+j-(k-56)=64*b+(j-(k-56)) by omega]

theorem evalPull (i : Nat) (h : legal j k) (s : Bus) (n : Nat) :
    eval (fun t => slide k (s t)) (64*i+j) n = eval s (64*i+other j k) n := by
  apply evalEq _ (upper _ _ _)
  intro t ht
  rw [slideAt _ _ _ _ h,atBit _ _ ht]

def opposite (f : Three Nat) (c : Nat) :=
  let u := f.get ((c+1)%3)
  let v := f.get ((c+2)%3)
  min u v+32*max u v

def Packet.side (p : Packet) (c : Nat) : Bus :=
  let u := p.ids.get ((c+1)%3)
  let v := p.ids.get ((c+2)%3)
  glue 5 (bottom p.all 5 u v) (upperOf p.all 5 u v)

theorem sideAt (hi : i<p.w) (hj : j<64) (c : Nat) :
    eval (p.side c) (64*i+j) 10=opposite (p.names i j) c := by
  have act := p.valid i j hi hj
  rw [Packet.side,evalGlue _ _ _ 5 5,evalMin act,evalMax act,readAt,readAt]
  rfl

end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

def seen (f : Nat → Nat) (n : Nat) := Nat.rec (motive:=fun _ => Nat) 0 (fun k a => Nat.lor a (f k)) n
def twice (f : Nat → Nat) (n : Nat) := Nat.rec (motive:=fun _ => Nat) 0 (fun k a => Nat.lor a (Nat.land (seen f k) (f k))) n

variable {f : Nat → Nat} {b n k m : Nat}

theorem seenAt (f : Nat → Nat) (n b : Nat) :
    (seen f n).testBit b=true ↔ ∃ k, k<n ∧ (f k).testBit b=true := by
  induction n with
  | zero => change (0:Nat).testBit b=true ↔ _;simp
  | succ n ih =>
    change (seen f n ||| f n).testBit b=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨k,hk,h⟩|h)
      · exact ⟨k,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨k,hk,h⟩
      by_cases q : k=n
      · exact .inr (q ▸ h)
      · exact .inl ⟨k,by omega,h⟩

theorem atMostOne (ok : twice f n=0)
    (hk : k<n) (hm : m<n) (x : (f k).testBit b=true) (y : (f m).testBit b=true) : k=m := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (twice f n ||| (seen f n &&& f n))=0 at ok
    have q := rightZero ok
    by_cases h : k=n
    · by_cases g : m=n
      · omega
      · have no := forbid q ((seenAt _ _ _).mpr ⟨m,by omega,y⟩)
        rw [←h,x] at no;contradiction
    · by_cases g : m=n
      · have no := forbid q ((seenAt _ _ _).mpr ⟨k,by omega,x⟩)
        rw [←g,y] at no;contradiction
      · exact ih (leftZero ok) (by omega) (by omega)

def deliver (w n : Nat) (f : Nat → Nat) (s : Bus) : Bus := fun j =>
  seen (fun k => f k &&& slide k (s j)) n

variable {i j w : Nat}
theorem deliverAt (hi : i<w) (hj : j<64) (ok : twice f 114=0)
    (hk : k<114) (h : legal j k) (x : (f k).testBit (64*i+j)=true) (s : Bus) (t : Nat) :
    eval (deliver w 114 f s) (64*i+j) t = eval s (64*i+other j k) t := by
  apply evalEq _ (upper _ _ _)
  intro r hr
  apply Bool.eq_iff_iff.mpr
  rw [deliver,seenAt,atBit _ _ hr]
  constructor
  · rintro ⟨m,hm,y⟩
    rw [Nat.testBit_and,Bool.and_eq_true] at y
    have e := atMostOne ok hk hm x y.1
    subst m
    rw [slideAt _ _ _ _ h] at y
    exact y.2
  · intro y
    exact ⟨k,hk,by rw [Nat.testBit_and,Bool.and_eq_true,slideAt _ _ _ _ h]
                   exact ⟨x,y⟩⟩

end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

namespace Packet
variable (p : Packet)
def want (c : Nat) := p.exchange c &&& p.active
def link (c k : Nat) :=
  p.want c &&& pull p.w k (p.want c) &&&
  eqMask p.all 10 (p.side c) (fun j => slide k (p.side c j))
def invalid (c : Nat) :=
  twice (p.link c) 114 ||| (seen (p.link c) 114 ^^^ p.want c)
def conflict := union 3 p.invalid
def dst (c : Nat) := choose (p.want c) (deliver p.w 114 (p.link c) (p.source c)) (p.source c)
def joins (i c j k : Nat) := k<114 ∧ (p.link c k).testBit (64*i+j)=true
def asks (i c j : Nat) := (p.want c).testBit (64*i+j)
end Packet

variable {p : Packet} {i j k c n : Nat}

theorem unpackUnion {f : Nat → Nat} (h : union n f=0) (hn : n≤64) (hc : c<n) : f c=0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.zero_testBit,Bool.eq_false_iff]
  intro q
  have on := (atUnion hn f b).mpr ⟨_,hc,q⟩
  rw [h,Nat.zero_testBit] at on
  contradiction

theorem joined (hi : i<p.w) (hj : j<64) (hk : k<114) :
    p.joins i c j k ↔ p.asks i c j=true ∧ legal j k ∧ p.asks i c (other j k)=true ∧
      opposite (p.names i j) c=opposite (p.names i (other j k)) c := by
  rw [Packet.joins,and_iff_right hk,Packet.link,Nat.testBit_and,Bool.and_eq_true,
    Nat.testBit_and,Bool.and_eq_true,pullAt hi hj hk,cmp (by decide),and_iff_right (p.valid _ _ hi hj)]
  constructor
  · rintro ⟨⟨a,h,d⟩,e⟩
    rw [evalPull i h,sideAt hi hj,sideAt hi (reverseEq hj hk h).1] at e
    exact ⟨a,h,d,e⟩
  · rintro ⟨a,h,d,e⟩
    rw [evalPull i h,sideAt hi hj,sideAt hi (reverseEq hj hk h).1]
    exact ⟨⟨a,h,d⟩,e⟩

theorem inverse (hi : i<p.w) (hj : j<64) (h : p.joins i c j k) :
    other j k<64 ∧ p.joins i c (other j k) (rev k) := by
  obtain ⟨a,u,d,e⟩ := (joined hi hj h.1).mp h
  obtain ⟨lt,sm,q,r⟩ := reverseEq hj h.1 u
  refine ⟨lt,(joined hi lt sm).mpr ?_⟩
  rw [r]
  exact ⟨d,q,a,e.symm⟩

theorem askIff (h : p.invalid c=0) :
    p.asks i c j=true ↔ ∃ k, p.joins i c j k := by
  have eq : seen (p.link c) 114=p.want c := xorMatch (rightZero h)
  rw [Packet.asks,←eq,seenAt];rfl

theorem asked (q : Sequence p i n) (hj : j<64) (h : p.asks i c j=true) : j<n := by
  rw [Packet.asks,Packet.want,Nat.testBit_and,Bool.and_eq_true] at h
  exact (q.valid j hj).mp h.2

end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

open Classical in
def Packet.partner (p : Packet) (i c j : Nat) :=
  if h : ∃ k, p.joins i c j k then other j h.choose else j

def Across (F : Nat → Three Nat) (n : Nat) (dest : Nat → Nat → Nat) :=
  ∀ c, c<3 → ∀ j, j<n → dest c j<n ∧ dest c (dest c j)=j ∧
    opposite (F j) c=opposite (F (dest c j)) c

variable {p : Packet} {i j k c n : Nat}

theorem unique (ok : p.invalid c=0) (h : p.joins i c j k) : p.partner i c j=other j k := by
  have x : ∃ k, p.joins i c j k := ⟨_,h⟩
  have u := x.choose_spec
  rw [Packet.partner,dif_pos x]
  exact congrArg (other j) (atMostOne (leftZero ok) u.1 h.1 u.2 h.2)

theorem identityAt (ok : p.invalid c=0) (h : ¬p.asks i c j=true) : p.partner i c j=j := by
  rw [askIff ok] at h
  rw [Packet.partner,dif_neg h]

namespace Sequence
variable (q : Sequence p i n)
include q
theorem across (cl : p.conflict=0) : Across (p.names i) n (p.partner i) := by
  intro c hc j hj
  have ok := unpackUnion cl (by decide) hc
  have lt : j<64 := by have := q.bound; omega
  by_cases a : p.asks i c j=true
  · obtain ⟨k,h⟩ := (askIff ok).mp a
    obtain ⟨s,r⟩ := inverse q.width lt h
    obtain ⟨_,u,d,e⟩ := (joined q.width lt h.1).mp h
    rw [unique ok h,unique ok r]
    exact ⟨asked q s d,(reverseEq lt h.1 u).2.2.2,e⟩
  · rw [identityAt ok a,identityAt ok a]
    exact ⟨hj,rfl,rfl⟩

theorem copied (cl : p.conflict=0) (hc : c<3) (hj : j<n) :
    eval (p.dst c) (64*i+j) 3=eval (p.source c) (64*i+p.partner i c j) 3 := by
  have ok := unpackUnion cl (by decide) hc
  have lt : j<64 := by have := q.bound;omega
  rw [Packet.dst,evalChoose]
  split
  next a =>
    obtain ⟨k,h⟩ := (askIff (i:=i) (j:=j) ok).mp a
    have l := ((joined q.width lt h.1).mp h).2.1
    rw [unique ok h,deliverAt q.width lt (leftZero ok) h.1 l h.2]
  next a => rw [identityAt ok (show ¬p.asks i c j=true from a)]
end Sequence

end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

abbrev Order := Nat → Three Nat
abbrev Swap := Nat → Nat → Nat

def nth (F : Order) (m : Nat → Nat) (c j : Nat) := m ((F j).get c)
def trim (F : Order) (m : Nat → Nat) (D : Swap) : Swap :=
  fun c j => if nth F m c j=nth F m c (D c j) then j else D c j
def charge (F : Order) (m : Nat → Nat) (D : Swap) (j c : Nat) :=
  encode (nth F m c j) (nth F m c (D c j))

def triple {α : Type} (f : Nat → α) : Three α := ⟨f 0,f 1,f 2⟩
def claim (F : Order) (m : Nat → Nat) (D : Swap) (j : Nat) :=
  rank 6 (sort (triple (charge F m D j)))

def OrderedFaces (T : Target) (F : Order) (n : Nat) :=
  (∀ j, j<n → triangle T (F j)) ∧
  (∀ j k, j<k → k<n → rank 5 (sort (F j)) < rank 5 (sort (F k)))

def admissible (t : Tables31) (T : Target) (r : Rates) (total : Nat) (keys : List Nat) :=
  ∃ (l m : Nat → Nat) (n : Nat) (F : Order) (D : Swap),
    (∀ x, x<31 → Label (T.deg x) (l x) (m x)) ∧
    total=correction t r l m ∧ OrderedFaces T F n ∧ Across F n D ∧
    (∀ c, c<3 → ∀ j, j<n → nth F m c j=nth F m c (D c j) → D c j=j) ∧
    keys=(List.range n).map (claim F m D)

variable {F : Order} {D : Swap} {m : Nat → Nat} {n c j : Nat}

theorem trimmed (h : Across F n D) (m : Nat → Nat) : Across F n (trim F m D) := by
  intro c hc j hj
  obtain ⟨lt,iv,e⟩ := h c hc j hj
  by_cases q : nth F m c j=nth F m c (D c j)
  · have eq : trim F m D c j=j := if_pos q
    rw [eq,eq];exact ⟨hj,rfl,rfl⟩
  · have eq : trim F m D c j=D c j := if_neg q
    rw [eq,trim,iv,if_neg (Ne.symm q)]
    exact ⟨lt,rfl,e⟩

theorem equalStay (F : Order) (m : Nat → Nat) (D : Swap) (c j : Nat) :
    nth F m c j=nth F m c (trim F m D c j) → trim F m D c j=j := by
  unfold trim
  split <;> simp_all

theorem chargeTrim (F : Order) (m : Nat → Nat) (D : Swap) (j c : Nat) :
    charge F m (trim F m D) j c=charge F m D j c := by
  unfold charge trim
  split
  next e => rw [e]
  next => rfl

end
end T31.Search.Packed.Wild

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

namespace Packet
variable (p : Packet)
def tint (c : Nat) := color p.active (p.source c) (p.dst c)
def palette := sorted p.all 6 (triple p.tint)
def key := join3 6 p.palette
def keyAt (i j : Nat) := eval p.key (64*i+j) 18
def fault := p.guard ||| p.overdraw ||| p.reject ||| p.edges ||| p.conflict
end Packet

structure Checked (p : Packet) : Prop where
  gd : p.guard=0
  ok : p.overdraw=0
  order : p.reject=0
  edges : p.edges=0
  cl : p.conflict=0

variable {p : Packet} {T : Target} {v : View} {row : Row} {i j k n c : Nat}

theorem checked (h : p.fault=0) : Checked p := by
  simp only [Packet.fault,Nat.or_eq_zero_iff] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

namespace Sequence
variable (q : Sequence p i n) (d : Draw p i T v row) (h : Checked p)
include q d h

theorem tintAt (hj : j<n) (hc : c<3) :
    eval (p.tint c) (64*i+j) 6=charge (p.names i) (p.mark i) (p.partner i) j c := by
  have act : p.active.testBit (64*i+j)=true := (q.valid _ (by have := q.bound; omega)).mpr hj
  have small (k) (hk : k<n) := (d.truth h.gd (q.indices h.edges hk (memberAt _ c))).max
  have lt := (q.across h.cl _ hc _ hj).1
  have orig := q.sourceAt h.edges hj hc
  have next := (q.copied h.cl hc hj).trans (q.sourceAt h.edges lt hc)
  rw [Packet.tint,colorAt act _ _ (by rw [orig];exact small _ hj) (by rw [next];exact small _ lt),orig,next]
  rfl

theorem keyEq (hj : j<n) :
    p.keyAt i j=claim (p.names i) (p.mark i) (trim (p.names i) (p.mark i) (p.partner i)) j := by
  have act := p.valid i j q.width (by have := q.bound;omega)
  rw [Packet.keyAt,Packet.key,evalJoin _ _ 6,Packet.palette,evalSort act]
  simp only [claim,triple,read,chargeTrim]
  rw [q.tintAt d h hj (by decide),q.tintAt d h hj (by decide),q.tintAt d h hj (by decide)]

theorem admitKeys :
    admissible p.t T p.cost (lane p.amount i) ((List.range n).map (p.keyAt i)) := by
  refine ⟨v.lab,p.mark i,n,p.names i,trim (p.names i) (p.mark i) (p.partner i),
    fun _ hj => d.truth h.gd hj,d.correct h.ok h.gd,
    ⟨fun _ hj => q.triangleAt h.edges d hj,fun _ _ lt hk => q.rankLT lt hk⟩,
    trimmed (q.across h.cl) _,fun c _ j _ => equalStay _ _ _ c j,?_⟩
  apply List.map_congr_left
  intro j hj
  exact q.keyEq d h (List.mem_range.mp hj)
end Sequence

end
end T31.Search.Packed.Wild
