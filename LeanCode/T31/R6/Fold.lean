module
public import T31.R6.Scatter
public import T31.R6.Degrees

@[expose] public section
namespace T31.Wide
open CAP Rims Finset
set_option maxHeartbeats 950000

abbrev bias : ℕ := 2199023255552
abbrev size : ℕ := 4398046511104
structure Has (d : ℕ) (u : Word) (x v b : ℕ) : Prop where
  room : Room (5^d) x b
  eq : slot wd x (idx u d) = v

variable {a d n cap j s x y b c : ℕ} {u : Word}

theorem Has.add (h : Has d u x b s) (k : Has d u y c j)
    (hu : Alphabet u) (hs : s+j < 2^wd) : Has d u (x+y) (b+c) (s+j) := by
  obtain ⟨rm,eq⟩ := h.room.add k.room hs
  exact ⟨rm,by rw [eq _ (idx_lt hu d),h.eq,k.eq]⟩

def runs (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => Nat.add (runs g t) (g t)

theorem run_sum (h : Good cap a d u) (hd : d≤8) {X f : ℕ → ℕ}
    (term : ∀ t, Has d u (X t) (f t) size) :
    Has d u (runs X d) (∑ t ∈ range d, f t) (d*size) := by
  suffices ∀ n ≤ d, Has d u (runs X n) (∑ t ∈ range n, f t) (n*size) from this d le_rfl
  intro n hn
  induction n with
  | zero =>
    simp only [runs,range_zero,sum_empty,zero_mul]
    exact ⟨⟨Nat.two_pow_pos _,by simp [slot_eq]⟩,by simp [slot_eq]⟩
  | succ n ih =>
    rw [runs,Nat.succ_mul,sum_range_succ]
    exact (ih (by omega)).add (term n) h.small (by norm_num [size,wd];omega)

def pair (d : ℕ) (f : ℕ → ℕ → ℕ) (t : ℕ) :=
  scatter d [t%d,(t+1)%d] (fun u => f (u (t%d)) (u ((t+1)%d)))

def quad (d : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) (t : ℕ) :=
  scatter d [t%d,(t+1)%d,(t+2)%d,(t+3)%d] (fun u =>
    f (u (t%d)) (u ((t+1)%d)) (u ((t+2)%d)) (u ((t+3)%d)))

theorem pair_lane (h : Good cap a d u) (hd : 0<d) (f : ℕ → ℕ → ℕ)
    (hf : ∀ x y, f x y ≤ size) (t : ℕ) :
    Has d u (pair d f t) (f (u t) (u (t+1))) size := by
  have ok := scatter_ok (need:=[t%d,(t+1)%d]) (f:=fun v => f (v (t%d)) (v ((t+1)%d)))
    (fun _ => hf _ _) (by decide)
    (by intro x y he;dsimp only;rw [he (t%d) (by simp),he ((t+1)%d) (by simp)]) (u:=u) h.small (d:=d)
    (by intro i hi;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
        rcases hi with rfl|rfl <;> exact Nat.mod_lt _ hd)
  exact ⟨ok.1,by simpa only [pair,h.wrap] using ok.2⟩

theorem quad_lane (h : Good cap a d u) (hd : 0<d) (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hf : ∀ x y z w, f x y z w ≤ size) (t : ℕ) :
    Has d u (quad d f t) (f (u t) (u (t+1)) (u (t+2)) (u (t+3))) size := by
  have ok := scatter_ok (need:=[t%d,(t+1)%d,(t+2)%d,(t+3)%d])
    (f:=fun v => f (v (t%d)) (v ((t+1)%d)) (v ((t+2)%d)) (v ((t+3)%d)))
    (fun _ => hf _ _ _ _) (by decide)
    (by intro x y he;dsimp only;rw [he (t%d) (by simp),he ((t+1)%d) (by simp),
        he ((t+2)%d) (by simp),he ((t+3)%d) (by simp)]) (u:=u) h.small (d:=d)
    (by intro i hi;simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
        rcases hi with rfl|rfl|rfl|rfl <;> exact Nat.mod_lt _ hd)
  exact ⟨ok.1,by simpa only [quad,h.wrap] using ok.2⟩

def illegal (a i j : ℕ) := if Nat.beq (a+i) 0 || Nat.beq (i+j) 0 then 32 else mark i

def bad (d a cap : ℕ) :=
  Nat.add (rep (5^d) (top + mark a - (cap+1))) (runs (pair d (illegal a)) d)

theorem not_bad (h : Good cap a d u) (hd : 0<d) (ht : d≤8) :
    ¬ tag (bad d a cap) (idx u d) := by
  have hi (x y) : illegal a x y ≤ size := by unfold illegal mark;split_ifs <;> decide
  have zero (t) : illegal a (u t) (u (t+1)) = mark (u t) := by
    have := h.spoke t; have := h.rim t; simp [illegal];omega
  have run := run_sum h ht (X:=pair d (illegal a)) (f:=fun t => mark (u t))
    (fun t => by rw [← zero];exact pair_lane h hd _ hi t)
  let b := top + mark a - (cap+1)
  have m : mark a ≤ 1 := by unfold mark;split <;> decide
  have z : b + d*size < 2^wd := by unfold b top;norm_num [size,wd];omega
  have r := repeat_ok (5^d) (a:=b) (by omega)
  have rp : Has d u (rep (5^d) b) b b := ⟨r.1,r.2 _ (idx_lt h.small d)⟩
  have eq := (rp.add run h.small z).eq
  intro fake
  have k := tag_ge fake
  unfold bad at k
  change top ≤ slot wd (rep (5^d) b + runs (pair d (illegal a)) d) (idx u d) at k
  rw [eq] at k
  have small : (∑ t ∈ range d, mark (u t)) ≤ d := by
    have e (i : ℕ) (_ : i ∈ range d) : mark (u i) ≤ 1 := by unfold mark;split <;> decide
    simpa using sum_le_sum e
  have := h.rare
  unfold b top at k
  omega

end T31.Wide
