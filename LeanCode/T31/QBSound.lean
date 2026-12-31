module
public import T31.QB
@[expose] public section
noncomputable section
namespace T31.Exit6.Red
open Labels
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem value (n : Nat) (f : Nat → Bool) : forceBool n f = f n := by cases n <;> rfl
theorem bit_eq (a b : Nat) : bit a b = 2^(32*a+b) := by
  change 1 <<< (32*a+b) = _
  rw [Nat.shiftLeft_eq,Nat.one_mul]
theorem front_eq (i j k : Nat) :
    front i j k = 2^(32*i+j) ||| (2^(32*j+k) ||| 2^(32*k+i)) := by
  change bit i j ||| (bit j k ||| bit k i) = _
  rw [bit_eq,bit_eq,bit_eq]

theorem fresh (i j k a : Nat) (hi : i<31) (hj : j<31) (hk : k<31) (ne : i ≠ j)
    (h : a &&& front i j k = 0) {l : List Arrow}
    (tail : once dir l (a ||| front i j k) = true) :
    once dir (arrows ⟨i,j,k⟩ ++ l) a = true := by
  let x := 32*j+k
  let y := 32*k+i
  let z := 32*i+j
  have xy : x ≠ y := by unfold x y;omega
  have xz : x ≠ z := by unfold x z;omega
  have yz : y ≠ z := by unfold y z;omega
  have eq : front i j k = (2^x ||| 2^y) ||| 2^z := by rw [front_eq,Nat.or_comm]
  have bit0 (p : Nat) (hp : (front i j k).testBit p = true) : a.testBit p = false := by
    have v := congrArg (fun n => n.testBit p) h
    simpa [hp] using v
  have ax := bit0 x (by simp [eq,Nat.testBit_two_pow])
  have ay := bit0 y (by simp [eq,Nat.testBit_two_pow])
  have az := bit0 z (by simp [eq,Nat.testBit_two_pow])
  simp only [arrows,List.cons_append,List.nil_append,once,value,dir]
  rw [eq,← Nat.or_assoc,← Nat.or_assoc] at tail
  change (!a.testBit x && (!(a ||| 2^x).testBit y &&
    (!((a ||| 2^x) ||| 2^y).testBit z && once dir l (((a ||| 2^x) ||| 2^y) ||| 2^z)))) = true
  simp [ax,ay,az,xy,xz,yz,tail]

theorem pack_ok (m : Nat) (l : List Trio) (u v : Nat) (p : packed m l u v = true) :
    once dir (l.flatMap arrows) u = true ∧
    ((l.flatMap arrows).all fun a => Nat.blt a.1 31 && Nat.blt a.2 31) = true ∧
    u ||| bits dir (l.flatMap arrows) = m ∧
    v ||| bits (fun a => dir a.swap) (l.flatMap arrows) = m := by
  induction l generalizing u v with
  | nil => simpa [packed,once,bits] using p
  | cons t l ih =>
    obtain ⟨i,j,k⟩ := t
    simp only [packed,value,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,Bool.not_eq] at p
    obtain ⟨⟨⟨⟨hi,hj⟩,hk⟩,ne⟩,zero,rem⟩ := p
    obtain ⟨a,b,c,d⟩ := ih _ _ rem
    rw [List.flatMap_cons]
    refine ⟨fresh i j k u hi hj hk (fun e => ne (Nat.beq_eq.mpr e)) zero a,?_,?_,?_⟩
    · simp [b,arrows,Nat.blt_eq,hi,hj,hk]
    · change (u ||| front i j k) ||| _ = m at c
      rw [front_eq,Nat.or_comm (2^(32*i+j)),Nat.or_assoc u,Nat.or_assoc,Nat.or_assoc] at c
      exact c
    · change (v ||| front j i k) ||| _ = m at d
      rw [front_eq,← Nat.or_assoc (2^(32*j+i)),Nat.or_comm _ (2^(32*k+j)),
          Nat.or_comm (2^(32*j+i)),Nat.or_assoc v,Nat.or_assoc,Nat.or_assoc] at d
      exact d

def Valid (s m : Nat) :=
  shape s = true ∧ (∀ a ∈ darts s, a.1 < 31 ∧ a.2 < 31) ∧ bits dir (darts s) = m
theorem record_ok {s m : Nat} (h : record s m = true) : Valid s m := by
  simp only [record,Bool.and_eq_true] at h
  obtain ⟨u,b,x,y⟩ := pack_ok _ _ _ _ h.2
  rw [Nat.zero_or] at x y
  have bound : ∀ a ∈ darts s, a.1 < 31 ∧ a.2 < 31 := by
    simpa only [darts,List.all_eq_true,Nat.blt_eq,Bool.and_eq_true] using b
  refine ⟨?_,bound,x⟩
  simp only [shape,balanced,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true,Nat.blt_eq]
  refine ⟨?_,⟨⟨u,?_⟩,x.trans y.symm⟩⟩
  · simpa only [Nat.beq_eq] using h.1
  · intro a ha
    have := bound a ha
    omega

theorem present {a : Arrow} {l : List Arrow} (h : a ∈ l) : (bits dir l).testBit (dir a) = true := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|e
    · exact .inl Nat.testBit_two_pow_self
    · exact .inr (ih e)

theorem stripe_ok : ∀ i<31, stripe.testBit (32*i) = true := by
  have t : (List.range 31).all (fun i => stripe.testBit (32*i)) = true := by decide +kernel
  simpa only [List.all_eq_true,List.mem_range] using t

theorem col_hit {m i j n : Nat} (p : Nat) (hi : i<31) (hj : j<n)
    (h : m.testBit (32*i+j) = true) :
    (cols m p n).testBit (32*i+get p j) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (_ <<< get p n ||| cols m p n).testBit _ = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|e
    · left
      change (((m >>> j) &&& stripe) <<< _).testBit _ = true
      rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel,
          Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_comm j,h,stripe_ok _ hi];rfl
    · exact .inr (ih e)

theorem row_hit {j : Job} {k p v n i a : Nat} (z : rows j k p v n = true) (hi : i<n)
    (ha : a<31) (h : v.testBit (32*i+a) = true) : j.bit k (get p i) a = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rows,Bool.and_eq_true,Nat.beq_eq] at z
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · have b : (bits32 v i).testBit a = true := by
        change ((v >>> (32*i)) &&& (2^32-1)).testBit a = true
        rw [Nat.testBit_and,Nat.testBit_shiftRight,h,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega)]
        rfl
      have g := congrArg (fun y => y.testBit a) z.1
      change (bits32 v i &&& (_ >>> (32*k))).testBit a = (bits32 v i).testBit a at g
      rw [Nat.testBit_and,Nat.testBit_shiftRight,b,Bool.true_and] at g
      exact g
    · exact ih z.2 e

theorem quick {j : Job} {k m : Nat} {h : Hit} (v : Valid h.code m)
    (p : accepts j k h m = true) : j.quick (k,h) = true := by
  rw [accepts,value,Bool.and_eq_true] at p
  have link (a : Arrow) (e : a ∈ darts h.code) : addr h (j.bit k) a.1 a.2 = true := by
    obtain ⟨hi,hb⟩ := v.2.1 a e
    have r := List.all_eq_true.mp p.1 a.2 (List.mem_range.mpr hb)
    rw [Bool.and_eq_true,Nat.blt_eq] at r
    have w := present e
    rw [v.2.2] at w
    exact row_hit p.2 hi r.1 (col_hit _ hi hb w)
  simp only [Job.quick,light,Bool.and_eq_true]
  refine ⟨p.1,List.all_eq_true.mpr ?_⟩
  intro t ht
  have E (a : Arrow) (ha : a ∈ arrows t) : a ∈ darts h.code := List.mem_flatMap.mpr ⟨_,ht,ha⟩
  have x := E (t.i,t.j) (by simp [arrows])
  have y := E (t.j,t.k) (by simp [arrows])
  have z := E (t.k,t.i) (by simp [arrows])
  simp only [face,Bool.and_eq_true,Nat.blt_eq]
  exact ⟨⟨⟨⟨⟨(v.2.1 _ x).1,(v.2.1 _ y).1⟩,(v.2.1 _ z).1⟩,link _ x⟩,link _ y⟩,link _ z⟩

abbrev Bank := Nat → List (Nat × Nat)
def OK (x : Bank) (a : Pages) :=
  a.Good ∧ ∀ i, ∀ v ∈ x i, v.1 ∈ a.words ∧ Valid v.1 v.2
def leaf (l : List (Nat × Nat)) : Bank := fun _ => l
def join (k : Nat) (a b : Bank) : Bank := fun i => bif Nat.blt i k then a i else b i
theorem single {l : List (Nat × Nat)} {w : List Nat}
    (t : l.all (fun a => record a.1 a.2) = true) (h : l.map Prod.fst = w) :
    OK (leaf l) (Pages.small w) := by
  subst w
  have v (p : Nat × Nat) (m : p ∈ l) : Valid p.1 p.2 := record_ok (List.all_eq_true.mp t _ m)
  refine ⟨Pages.one (List.all_eq_true.mpr ?_),fun _ p e => ⟨List.mem_map.mpr ⟨p,e,rfl⟩,v _ e⟩⟩
  intro z m
  obtain ⟨p,e,rfl⟩ := List.mem_map.mp m
  exact (v p e).1

theorem step {a b : Pages} {u v : Bank} (k : Nat) (x : OK u a) (y : OK v b) :
    OK (join k u v) (Pages.join k a b) := by
  refine ⟨Pages.step k x.1 y.1,?_⟩
  intro i p e
  unfold join at e
  cases h : Nat.blt i k <;> rw [h] at e
  · have g := y.2 i p e
    exact ⟨List.mem_append.mpr (.inr g.1),g.2⟩
  · have g := x.2 i p e
    exact ⟨List.mem_append.mpr (.inl g.1),g.2⟩

theorem more {x : Bank} {j : Job} {a b : Keys} (h : part x j a = true) (u : part x j b = true) :
    part x j (a++b) = true := by
  unfold part at *
  rw [List.all_append,h,u]
  rfl
theorem bound {x : Bank} {a : Pages} (h : OK x a) {j : Job} {l : Keys}
    (s : part x j l = true) (e : l.map Prod.fst = j.exits) : j.Bound a.words := by
  have v (p : Nat × Nat × Hit × Nat) (m : p ∈ l) :
      p.2.2.1.code ∈ a.words ∧ j.quick (p.1,p.2.2.1) = true := by
    have r := List.all_eq_true.mp s p m
    unfold one at r
    split at r
    · contradiction
    · rename_i n q eq
      rw [Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq] at r
      have g := h.2 _ _ (List.mem_of_getElem? eq)
      change n ∈ a.words ∧ Valid n q at g
      rw [← r.1.1] at g
      exact ⟨g.1,quick g.2 r.2⟩
  refine ⟨l.map (fun p => (p.1,p.2.2.1)),?_,?_,?_⟩
  · rw [List.map_map];exact e
  · apply List.all_eq_true.mpr
    intro w m
    obtain ⟨p,b,rfl⟩ := List.mem_map.mp m
    exact (v p b).2
  · apply List.all_eq_true.mpr
    intro w m
    obtain ⟨p,b,rfl⟩ := List.mem_map.mp m
    exact List.contains_iff_mem.mpr (v p b).1
end T31.Exit6.Red
