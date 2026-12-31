module
public import T31.R6.Wheel

@[expose] public section

namespace T31.Rims
open CaseGeometry Face Finset Assembly
noncomputable section
set_option maxHeartbeats 1000000
variable {Y : Config} {A : Faceted Y} {i j k : Label}

def mark (n : ℕ) := if n = 4 then 1 else 0
def count (c : Label → ℕ) := ∑ i, mark (c i)
structure Coloring (A : Faceted Y) (c : Label → ℕ) (cap : ℕ) : Prop where
  range : ∀ i, c i < 5
  adj : ∀ i j, A.Edge i j → 0 < c i + c j
  bound : count c ≤ cap

structure Legal (cap a b c x y w : ℕ) : Prop where
  small : a < 5 ∧ b < 5 ∧ c < 5 ∧ x < 5 ∧ y < 5 ∧ w < 5
  ends : 0 < a + b ∧ 0 < b + c ∧ 0 < c + a
  pairs : 0 < b + x ∧ 0 < c + x ∧ 0 < c + y ∧ 0 < a + y ∧ 0 < a + w ∧ 0 < b + w
  rare : mark a + mark b + mark c + mark x + mark y + mark w ≤ cap

theorem outer (g : Ready31 A) (t : A.atlas.Tri j i k) :
    A.atlas.turn j k ≠ i ∧ A.atlas.turn j k ≠ j ∧ A.atlas.turn j k ≠ k ∧
    A.atlas.turn j k ≠ A.atlas.turn k i := by
  let x := A.atlas.turn j k
  let y := A.atlas.turn k i
  have q := step g (i:=k) (j:=j) t.c.edge
  have r := step g (i:=i) (j:=k) t.b.edge
  have nne : x ≠ i := fun e => t.b.not_rev g.sphere.toRegular ⟨q.a.edge,e⟩
  refine ⟨nne,g.sphere.ne q.c.edge,(g.sphere.ne q.b.edge).symm,?_⟩
  intro eq
  have e : A.atlas.turn x k = i := by rw [show x = y from eq]; exact r.c.next
  have e' : A.atlas.turn j k = x := rfl
  apply g.sphere.no_small k {i,j,x}
    ((card_insert_le ..).trans (by have := card_insert_le j ({x} : Finset Label);simp at this;omega))
    (by simp : i ∈ ({i,j,x}:Finset Label)) t.b.edge
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl <;> simp only [mem_insert,mem_singleton,t.b.next,e,e',true_or,or_true]

theorem distinct (g : Ready31 A) (t : A.atlas.Tri j i k) :
    [i,j,k,A.atlas.turn j k,A.atlas.turn k i,A.atlas.turn i j].Nodup := by
  obtain ⟨a,b,c,d⟩ := outer g t
  obtain ⟨e,f,h,l⟩ := outer g t.rot.rot
  obtain ⟨m,n,o,p⟩ := outer g t.rot
  have ij := (g.sphere.ne t.a.edge).symm
  have ik := g.sphere.ne t.b.edge
  have jk := (g.sphere.ne t.c.edge).symm
  simp [ij,ik,jk,a.symm,b.symm,c.symm,d,e.symm,f.symm,h.symm,l,m.symm,n.symm,o.symm,p.symm]

theorem Coloring.legal {c : Label → ℕ} {cap : ℕ} (co : Coloring A c cap)
    (g : Ready31 A) (t : A.atlas.Tri j i k) :
    Legal cap (c i) (c j) (c k) (c (A.atlas.turn j k)) (c (A.atlas.turn k i))
      (c (A.atlas.turn i j)) := by
  have q := step g (i:=k) (j:=j) t.c.edge
  have r := step g (i:=i) (j:=k) t.b.edge
  have s := step g (i:=j) (j:=i) t.a.edge
  refine ⟨⟨co.range _,co.range _,co.range _,co.range _,co.range _,co.range _⟩,
    ⟨co.adj _ _ (g.sphere.rev t.a.edge),co.adj _ _ (g.sphere.rev t.c.edge),
     co.adj _ _ (g.sphere.rev t.b.edge)⟩,
    ⟨co.adj _ _ (g.sphere.rev q.c.edge),co.adj _ _ q.b.edge,
     co.adj _ _ (g.sphere.rev r.c.edge),co.adj _ _ r.b.edge,
     co.adj _ _ (g.sphere.rev s.c.edge),co.adj _ _ s.b.edge⟩,?_⟩
  let l := [i,j,k,A.atlas.turn j k,A.atlas.turn k i,A.atlas.turn i j]
  have h : ∑ u ∈ l.toFinset, mark (c u) ≤ cap :=
    (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans co.bound
  rw [List.sum_toFinset _ (distinct g t)] at h
  simpa [add_assoc] using h

end
end T31.Rims
