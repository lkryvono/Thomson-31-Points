module
public import T31.Spin17

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Slip
open CaseGeometry Face Rims Finset Assembly Census Words Ledger15 CAP
noncomputable section

def tally (a x : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => tally a x n + Redis.one a (slot 2 x n)
theorem tally_sum (a x n : ℕ) : tally a x n = ∑ j ∈ range n, Redis.one a (slot 2 x j) := by
  induction n <;> simp [tally, *,sum_range_succ]

def issued (s : Folded) (d x ref rot price : ℕ) :=
  match s.words[ref/128]? with
  | none => false
  | some z =>
    let w := Speed.field z.1 200 (ref%128)
    Nat.blt (ref%128) z.2 && Nat.beq (center w) d && Nat.beq (charge w) price &&
      Lanes.every (fun j => Nat.beq (letter w j) (slot 2 x ((rot+j)%(d+4)))) (d+7)

/-- 48-bit exact frozen fee, 16-bit index in the posted oriented table,
and 8-bit rotation. Reserved indices are local impossibility witnesses. -/
def inspect (s : Folded) (d x record : ℕ) :=
  let z := Speed.field record 16 3
  let j := Speed.field record 8 8
  bif Nat.beq z 65535 then Nat.blt j (d+4) && Nat.beq (d + slot 2 x j) 0
  else bif Nat.beq z 65534 then Nat.blt j (d+4) &&
    Nat.beq (slot 2 x j + slot 2 x ((j+1)%(d+4))) 0
  else bif Nat.beq z 65533 then Nat.blt j 4 &&
    Nat.blt (Ledger15.multiplicity s.key j) (Redis.one j d + tally j x (d+4))
  else issued s d x z j (Speed.field record 48 0)

theorem present {s : Folded} {d x v : ℕ} (a : Allowed s.key d x) (h : inspect s d x v = true) :
    ∃ r w, posted s.words w ∧ center w = d ∧ charge w = Speed.field v 48 0 ∧
      ∀ j<d+7, letter w j = slot 2 x ((r+j)%(d+4)) := by
  let z := Speed.field v 16 3
  let r := Speed.field v 8 8
  have yes : issued s d x z r (Speed.field v 48 0) = true := by
    unfold inspect at h
    dsimp only at h
    cases t : Nat.beq z 65535 with
    | true =>
      simp only [z] at t
      simp only [t,Bool.cond_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
      exact False.elim ((a.rim _ h.1).ne' h.2)
    | false =>
      simp only [z] at t
      simp only [t,Bool.cond_false] at h
      cases u : Nat.beq z 65534 with
      | true =>
        simp only [z] at u
        simp only [u,Bool.cond_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
        exact False.elim ((a.consecutive _ h.1).ne' h.2)
      | false =>
        simp only [z] at u
        simp only [u,Bool.cond_false] at h
        cases e : Nat.beq z 65533 with
        | true =>
          simp only [z] at e
          simp only [e,Bool.cond_true,Bool.and_eq_true,Nat.blt_eq,tally_sum] at h
          exact False.elim ((a.cap _ h.1).not_gt h.2)
        | false =>
          simp only [z] at e
          simp only [e,Bool.cond_false] at h
          exact h
  unfold issued at yes
  cases b : s.words[z/128]? with
  | none => simp [b] at yes
  | some y =>
    simp only [b,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at yes
    obtain ⟨⟨⟨sm,m⟩,q⟩,g⟩ := yes
    exact ⟨r,_,⟨y,List.mem_of_getElem? b,_,sm,rfl⟩,m,q,
      fun i hi => Nat.beq_eq.mp (Lanes.all_true g _ hi)⟩

structure Index where
  book : Folded
  read : ℕ → ℕ → ℕ
namespace Index
variable (c : Index)
def group (d m n : ℕ) :=
  Lanes.every (fun j => inspect c.book d (m+j) (c.read d (m+j))) n
def ready :=
  Nat.blt c.book.key 1024 && Lanes.every (fun d => c.group d 0 (2^(2*(d+4)))) 4
theorem append {d k n : ℕ} (e : c.group d 0 k = true) (h : c.group d k n = true) :
    c.group d 0 (k+n) = true := by
  induction n with
  | zero => exact e
  | succ n ih =>
    simp only [group,Lanes.every,Bool.and_eq_true] at h ⊢
    exact ⟨ih h.1,by rw [zero_add]; exact h.2⟩
variable {Y : Config} {A : Faceted Y}
def price (A : Faceted Y) (f : T31.Label → ℕ → T31.Label) (i : T31.Label) :=
  Speed.field (c.read (color A i) (labelWord A i (f i))) 48 0
theorem reads (h : c.ready=true) (g : Ready31 A) (hi : ∀ i, deg A i ≤ 8)
    (lo : (eight A).card ≤ 1) (k : c.book.key=index A)
    {f : T31.Label → ℕ → T31.Label} (w : ∀ i, Wheel A i (f i)) :
    c.book.Reads A (c.price A f) := by
  rw [ready,Bool.and_eq_true,Nat.blt_eq] at h
  have q : index A<1024 := k ▸ h.1
  intro i
  have u := legal g hi lo q (w i)
  have e := Lanes.all_true (Lanes.all_true h.2 _ u.middle) _ u.length
  simp only [zero_add] at e
  rw [← k] at u
  obtain ⟨r,m,p,s,t,l⟩ := present u e
  have d : color A i+4=deg A i := by
    have : 4≤deg A i := g.four i
    unfold color
    omega
  refine ⟨m,fun j => f i (r+j),p,⟨roll g (w i) r,s,s ▸ d,?_⟩,t.symm⟩
  intro j hj
  rw [l j (by omega),d,digits g hi lo q _ (Nat.mod_lt _ (by omega)),(w i).wrap]
end Index
end
end T31.Slip

-- The local theorem audit includes private lemmas.
