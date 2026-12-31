module
public import T31.Mixed
public import T31.LabelDeletes

@[expose] public section
namespace T31.Labels.Mix
open Plain (Table offset)
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

/-- All four signed transfer frequencies are biased by the total mass.
The unrestricted leading lane carries the mean angular coefficient. -/
def repr (u : Mean) (m x : ℕ) : Prop :=
  ∃ a b c d w : ℕ, x = lane a b c d w ∧
    u.w = ↑w ∧ u.e.a + ↑m = ↑a ∧ u.e.b + ↑m = ↑b ∧ u.e.c + ↑m = ↑c ∧ u.e.d + ↑m = ↑d ∧
    a ≤ 2*m ∧ b ≤ 2*m ∧ c ≤ 2*m ∧ d ≤ 2*m

theorem digit_bound (n : ℕ) (hn : n < 9) :
    let v := digit n
    (0 ≤ v.a+1 ∧ v.a+1 ≤ 2) ∧ (0 ≤ v.b+1 ∧ v.b+1 ≤ 2) ∧
    (0 ≤ v.c+1 ∧ v.c+1 ≤ 2) ∧ (0 ≤ v.d+1 ∧ v.d+1 ≤ 2) := by
  interval_cases n <;> decide

theorem update {u : Mean} {m x : ℕ} (a : repr u m x) (p : Table) (i n : ℕ) :
    repr (count p.rates u i n) (m+n) (x+n*code p i) := by
  obtain ⟨a,b,c,d,w,rfl,ew,ea,eb,ec,ed,ha,hb,hc,hd⟩ := a
  let v := digit (i % 9)
  have f := digit_bound (i%9) (by omega)
  change (0 ≤ v.a+1 ∧ v.a+1 ≤ 2) ∧ (0 ≤ v.b+1 ∧ v.b+1 ≤ 2) ∧
    (0 ≤ v.c+1 ∧ v.c+1 ≤ 2) ∧ (0 ≤ v.d+1 ∧ v.d+1 ≤ 2) at f
  have step {j y : ℤ} {b : ℕ} (e : j + ↑m = ↑b) (l : b ≤ 2*m) (g : 0 ≤ y+1 ∧ y+1 ≤ 2) :
      j+n*y+↑(m+n:ℕ) = ↑(b+n*(y+1).toNat:ℕ) ∧ b+n*(y+1).toNat ≤ 2*(m+n) := by
    constructor
    · simp only [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg g.1]
      linear_combination e
    · have h := Nat.mul_le_mul_left n (by omega : (y+1).toNat ≤ 2)
      omega
  have A := step ea ha f.1
  have B := step eb hb f.2.1
  have C := step ec hc f.2.2.1
  have D := step ed hd f.2.2.2
  refine ⟨a+n*(v.a+1).toNat,b+n*(v.b+1).toNat,c+n*(v.c+1).toNat,d+n*(v.d+1).toNat,
    w+n*p.W (i/9),?_,?_,A.1,B.1,C.1,D.1,A.2,B.2,C.2,D.2⟩
  · simp only [code,lane,v]
    ring
  · simp only [count,Plain.Table.rates,Int.ofNat_eq_natCast,ew,Nat.cast_add,Nat.cast_mul]

theorem recover {u : Mean} {m x : ℕ} (h : repr u m x) (h0 : 2*m < radix) : take x m = u := by
  obtain ⟨a,b,c,d,w,rfl,ew,ea,eb,ec,ed,ha,hb,hc,hd⟩ := h
  have pos : 0 < radix := by decide
  have q {a b : ℕ} (ha : a ≤ 2*m) : (a+radix*b)/radix = b := by
    rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (ha.trans_lt h0),zero_add]
  have r {a b : ℕ} (ha : a ≤ 2*m) : (a+radix*b)%radix = a := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ha.trans_lt h0)]
  simp only [take,lane,q ha,q hb,q hc,q hd,r ha,r hb,r hc,r hd]
  rcases u with ⟨x,⟨y,z,s,t⟩⟩
  simp only [Mean.mk.injEq,Vec.mk.injEq] at *
  simp only [Int.ofNat_eq_natCast]
  omega

variable (p : Table)
structure Matches (u : Acc) (s : Total) : Prop where
  ok : u.ok = s.ok
  count : u.mass = s.mass
  price : (u.fee : ℤ) - ↑(offset*u.mass:ℕ) = s.bill
  a : repr s.a u.mass u.a
  b : repr s.b u.mass u.b
  c : repr s.c u.mass u.c

theorem matches_fold (l : List Atom) : Matches (fold p l) (sum p.rates l) := by
  induction l with
  | nil =>
    have zero : repr start 0 0 := by
      exact ⟨0,0,0,0,0,by simp [lane],by simp [start],by simp [start,blank],by simp [start,blank],
        by simp [start,blank],by simp [start,blank],le_rfl,le_rfl,le_rfl,le_rfl⟩
    exact ⟨rfl,rfl,by simp [fold,sum],zero,zero,zero⟩
  | cons z l ih =>
    refine ⟨?_,?_,?_,update ih.a p z.i z.m,update ih.b p z.j z.m,update ih.c p z.k z.m⟩
    · simp only [fold,sum,ih.ok]
    · simp only [fold,sum,ih.count]
    · simp only [fold,sum]
      rw [← ih.price]
      simp only [Plain.Table.rates,Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_mul]
      ring

theorem unpack_eq (l : List Atom) (h : 2*(fold p l).mass < radix) :
    unpack (fold p l) = sum p.rates l := by
  have e := matches_fold p l
  unfold unpack
  rw [recover e.a h,recover e.b h,recover e.c h,e.ok,Int.ofNat_eq_natCast,Int.ofNat_eq_natCast,e.price,e.count]

theorem run_eq (g : Guide) (lo : 2*g.D < radix) (ts : List Trio) (l : ℕ)
    (ok : (run p g ts l).ok = true) : run p g ts l = Labels.run p.rates g ts l := by
  induction ts generalizing l with
  | nil => rfl
  | cons t ts ih =>
    simp only [run,Bool.and_eq_true,beq_iff_eq] at ok
    have e := matches_fold p (head l)
    have h : 2*(fold p (head l)).mass < radix := by rw [ok.1.2];exact lo
    simp only [run,Labels.run,ih _ ok.2,unpack_eq p _ h,e.ok,e.count]

theorem pass {p : Table} {w : Record} (ok : accept p w = true) :
    Labels.accept p.rates w = true := by
  unfold accept check at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  have e := run_eq p _ ok.2.2.1 _ _ ok.1
  rw [e] at ok
  simp only [Labels.accept,Labels.check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨ok.1,ok.2.1,ok.2.2.2⟩
theorem deletes {p : Table} {w : Record} (ok : accept p w = true) :
    Deletes p.rates w.code := Labels.deletes (pass ok)
end T31.Labels.Mix

-- The local theorem audit includes private lemmas.
