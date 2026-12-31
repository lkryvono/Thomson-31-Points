module
meta import T31Reader
public import T31.Caps
public import T31.Slot

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed

def Card (P : Nat → Prop) (n : Nat) :=
  ∃ xs : List Nat, xs.Nodup ∧ (∀ j, j ∈ xs ↔ P j) ∧ n=xs.length
def ExactTarget (T : Target) := ∀ j, j<31 → Card (T.adj j) (T.deg j)

variable {P Q : Nat → Prop} {n m k l : Nat}
theorem Card.transfer (h : Card P n) (p : ∀ j, P j ↔ Q j) : Card Q n := by
  obtain ⟨xs,nd,eq,len⟩ := h
  exact ⟨xs,nd,fun j => (eq j).trans (p j),len⟩

theorem Card.add (h : Card P n) (p : ¬P k) : Card (fun j => P j ∨ j=k) (n+1) := by
  obtain ⟨xs,nd,eq,len⟩ := h
  refine ⟨k::xs,List.nodup_cons.mpr ⟨fun q => p ((eq k).mp q),nd⟩,?_,by rw [List.length_cons,len]⟩
  intro j
  rw [List.mem_cons,eq,or_comm]

theorem Card.addIf (h : Card P n) (add : Prop) [Decidable add] (p : ¬P k ↔ add) :
    Card (fun j => P j ∨ j=k) (n+(if add then 1 else 0)) := by
  split
  next q => exact h.add (p.mpr q)
  next q =>
    have e : P k := Classical.byContradiction (fun b => q (p.mp b))
    refine h.transfer (fun j => ⟨.inl,?_⟩)
    rintro (p|rfl) <;> assumption

theorem Card.le (h : Card P n) (b : Card Q m) (sub : ∀ j, P j → Q j) : n≤m := by
  obtain ⟨xs,nd,mem,rfl⟩ := h
  obtain ⟨ys,_,hit,rfl⟩ := b
  exact nd.length_le_of_subset (fun j hj => (hit j).mpr (sub j ((mem j).mp hj)))

theorem Card.missing1 (h : Card P n) (b : Card Q m) (sub : ∀ j, P j → Q j)
    (y : Q k) (p : ¬P k) : n+1≤m :=
  (h.add p).le b (by rintro j (q|rfl); exact sub j q; exact y)

theorem Card.missing2 (h : Card P n) (b : Card Q m) (sub : ∀ j, P j → Q j)
    (ne : k≠l) (y : Q k) (z : Q l) (p : ¬P k) (q : ¬P l) : n+2≤m :=
  (h.add p).missing1 b (by rintro j (r|rfl); exact sub j r; exact y) z
    (fun s => s.elim q (Ne.symm ne))

variable {T : Target} {t : Tables31} {d : Edit} {v : View} {i j a b r c h : Nat}

def addView (t : Tables31) (v : View) (a b l r c h : Nat) (L : Nat → Prop)
    (lab cap : Nat → Nat) : View :=
  ⟨size v c,putDart v a b c,inserted v a b l r c h L,drawn v a b l r c,cap,lab,
    belowQuota t lab (size v c)⟩

def afterAdj (v : View) (a b c j k : Nat) := putDart v a b c j k ∨ putDart v a b c k j

structure Scalar (v : View) (T : Target) (a b l r c h : Nat) : Prop where
  co : Corners T v a b l r c h
  real : Real T v
  degree : ∀ j, j<v.n → Card (v.adj j) (v.drawn j)

namespace Scalar
variable (f : Scalar v T a b l r c h)
include f

theorem ha : a<v.n := (f.real.dom f.co.base).2
theorem hb : b<v.n := (f.real.dom f.co.base).1
theorem hc : c<31 := f.co.corner.1
theorem limitC : c≤v.n := f.co.whereC.elim (fun q => Nat.le_of_lt q.1) Nat.le_of_eq

theorem sizeLe : size v c≤31 := by
  have := f.real.size
  have := f.hc
  unfold size
  omega

theorem inSize : j<size v c ↔ j<v.n ∨ c=j := by
  have := f.limitC
  unfold size
  omega

theorem born (used : j<size v c) (new : ¬j<v.n) :
    j=c ∧ c=v.n ∧ drawn v a b l r c j=2 := by
  have := f.limitC
  have q := f.inSize.mp used
  have e : j=c := by omega
  have cnew : c=v.n := by omega
  have ca := f.co.corner.2.1
  have cb := f.co.corner.2.2
  have u : ¬gain v a b l r c j := by unfold gain;omega
  have w : ¬twice v l r c j := by unfold twice;omega
  rw [drawn,once,pre,if_neg u,if_neg w,if_neg new]
  exact ⟨e,cnew,rfl⟩

theorem aNeighbors (j : Nat) : v.adj a j ∨ j=c ↔ afterAdj v a b c a j := by
  have ab := f.co.ne
  have ca := f.co.corner.2.1
  have base := f.co.base
  unfold afterAdj putDart View.adj
  grind

theorem bNeighbors (j : Nat) : v.adj b j ∨ j=c ↔ afterAdj v a b c b j := by
  have ab := f.co.ne
  have cb := f.co.corner.2.2
  have base := f.co.base
  unfold afterAdj putDart View.adj
  grind

theorem cNeighbors (j : Nat) : (v.adj c j ∨ j=a) ∨ j=b ↔ afterAdj v a b c c j := by
  obtain ⟨_,ca,cb⟩ := f.co.corner
  unfold afterAdj putDart View.adj
  grind

theorem made (used : j<size v c) : Card (afterAdj v a b c j) (drawn v a b l r c j) := by
  obtain ⟨_,ca,cb⟩ := f.co.corner
  have ab := f.co.ne
  have ac := f.co.acOld
  have bc := f.co.bcOld
  by_cases ja : j=a
  · subst j
    have old : Card (v.adj a) (v.drawn a) := f.degree _ f.ha
    have g : gain v a b l r c a ↔ c≠l := by unfold gain;omega
    have no : ¬twice v l r c a := by unfold twice;omega
    rw [drawn,once,pre,if_pos f.ha,if_neg no]; simp only [g]
    exact (old.addIf (c≠l) (not_congr ac)).transfer f.aNeighbors
  by_cases jb : j=b
  · subst j
    have old : Card (v.adj b) (v.drawn b) := f.degree _ f.hb
    have g : gain v a b l r c b ↔ c≠r := by unfold gain;omega
    have no : ¬twice v l r c b := by unfold twice;omega
    rw [drawn,once,pre,if_pos f.hb,if_neg no]; simp only [g]
    exact (old.addIf (c≠r) (not_congr bc)).transfer f.bNeighbors
  by_cases jc : j=c
  · subst j
    by_cases q : c<v.n
    · have old : Card (v.adj c) (v.drawn c) := f.degree _ q
      have ne1 : ¬v.adj c a ↔ c≠l := not_congr ((show v.adj c a ↔ v.adj a c from or_comm).trans ac)
      have ne2 : ¬(v.adj c b ∨ b=a) ↔ c≠r := by
        have rev : v.adj c b ↔ c=r := (show v.adj c b ↔ v.adj b c from or_comm).trans bc
        simp [rev,Ne.symm ab]
      have eq : drawn v a b l r c c = v.drawn c+(if c≠l then 1 else 0)+(if c≠r then 1 else 0) := by
        unfold drawn once pre gain twice
        repeat' first | split | omega
      rw [eq]
      exact ((old.addIf _ ne1).addIf _ ne2).transfer f.cNeighbors
    · rw [(f.born used q).2.2]
      refine ⟨[a,b],by simp [ab],?_,rfl⟩
      intro k
      have no : ¬v.adj c k := View.flip (f.real.new (Nat.le_of_not_gt q))
      rw [←f.cNeighbors]
      simp [no]
  have old := (f.inSize.mp used).resolve_right (Ne.symm jc)
  have no : ¬twice v l r c j := by unfold twice;omega
  have none : ¬gain v a b l r c j := by unfold gain;omega
  rw [drawn,once,pre,if_neg no,if_neg none,if_pos old,Nat.add_zero]
  have count : Card (v.adj j) (v.drawn j) := f.degree _ old
  refine count.transfer (fun k => ?_)
  unfold View.adj afterAdj putDart
  grind

end Scalar

theorem Visit.made (f : Visit d i t v T a b l r c h)
    (used : j<size v c) : Card (afterAdj v a b c j) (drawn v a b l r c j) :=
  Scalar.made ⟨f.co,f.real,f.valid.degree⟩ used

end T31.Search.Packed
