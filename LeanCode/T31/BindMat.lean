module
public import T31.Mapped13
@[expose] public section
noncomputable section
namespace G16.Toll
open Speed
namespace Target
def compare (i j x p q : Nat) (t : Target) : Bool :=
  let n := bif t.rev then 48*j+i else 48*i+j
  Nat.beq (G.get t.J n) (G.get x (6*t.u)) && Nat.beq p t.p && Nat.beq q t.q
def grid (a : Ledger) (p q K first count : Nat) (ts : List Target) :=
  Lanes.every (fun j => Lanes.every (fun r =>
     ts.all (compare (first+r) j ((a (K*(first+r)+j)).rate.T p q) p q)) count) K
def LineUp (a : Ledger) (K lo hi : Nat) (ts : List Target) :=
  ∀ t ∈ ts, ∀ i j, lo≤i → i<hi → j<K →
  G.get t.J (bif t.rev then 48*j+i else 48*i+j) = G.get ((a (K*i+j)).rate.T t.p t.q) (6*t.u)

theorem part {a : Ledger} {p q K first count : Nat} {ts : List Target} (stop : Nat)
    (e : first+count=stop) (h : grid a p q K first count ts = true) :
    LineUp a K first stop ts := by
  intro t ht i j lo hi b
  unfold grid at h
  have z := all h b
  have v := all z (i:=i-first) (by omega)
  rw [Nat.add_sub_of_le lo] at v
  have l := List.all_eq_true.mp v t ht
  simp only [compare,Bool.and_eq_true,Nat.beq_eq] at l
  rw [← l.2,← l.1.2]
  exact l.1.1
theorem cat {a : Ledger} {K l u : Nat} {ts : List Target} (m : Nat)
    (x : LineUp a K l m ts) (y : LineUp a K m u ts) : LineUp a K l u ts := by
  intro t ht i j lo hi b
  by_cases z : i<m
  · exact x t ht i j lo z b
  · exact y t ht i j (by omega) hi b
def Pass (a : Ledger) (K : Nat) (ts : List Target) := ∀ t ∈ ts, t.Same a K
theorem certify {a : Ledger} {K : Nat} {ts : List Target} (h : LineUp a K 0 K ts) :
    Pass a K ts := by
  intro t ht i j u v
  unfold pair
  cases e : t.rev with
  | false =>
    have r := h _ ht i j (Nat.zero_le _) u v
    rw [e,Nat.mul_comm K i] at r
    exact r
  | true =>
    have r := h _ ht j i (Nat.zero_le _) v u
    rw [e,Nat.mul_comm K j] at r
    exact r
theorem unite {a : Ledger} {K : Nat} {x y : List Target}
    (l : Pass a K x) (r : Pass a K y) : Pass a K (x++y) := by
  intro t h
  rcases List.mem_append.mp h with u|u
  · exact l _ u
  · exact r _ u
end Target
end G16.Toll
end
