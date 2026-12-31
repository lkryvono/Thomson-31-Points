module
meta import T31Reader
public import T31.GeoReady

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

variable {A : Hull27.Atlas} {t : Tables31} {seed : Hull27.Label}
    {u : ℕ → Hull27.Label} {n i j r : ℕ}

def shift (n r i : ℕ) := (r+i)%n
def invert (n r i : ℕ) := (r+n-i)%n
def roll (n r : ℕ) (b : Bool) (i : ℕ) := if b then invert n r i else shift n r i

theorem shiftNext (hi : i<n) : shift n r ((i+1)%n)=(shift n r i+1)%n := by
  simp only [shift,Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]

theorem invertNext (hr : r<n) (hi : i<n) : (invert n r ((i+1)%n)+1)%n=invert n r i := by
  unfold invert
  rw [Nat.mod_add_mod]
  by_cases e : i+1=n
  · rw [e,Nat.mod_self,Nat.sub_zero,show r+n-i=r+1 by omega,add_right_comm,
      Nat.add_mod_right]
  · rw [Nat.mod_eq_of_lt (by omega : i+1<n),show r+n-(i+1)+1=r+n-i by omega]

theorem invertShift (hr : r<n) (hi : i<n) : invert n r (shift n r i)=(n-i)%n := by
  unfold shift invert
  by_cases low : r+i<n
  · rw [Nat.mod_eq_of_lt low,show r+n-(r+i)=n-i by omega]
  · rw [Nat.mod_eq_sub_mod (by omega : n≤r+i),Nat.mod_eq_of_lt (by omega : r+i-n<n),
      show r+n-(r+i-n)=(n-i)+n by omega,Nat.add_mod_right]

theorem invertTwice (hr : r<n) (hi : i<n) : invert n r (invert n r i)=i := by
  unfold invert
  by_cases low : r+n-i<n
  · rw [Nat.mod_eq_of_lt low,show r+n-(r+n-i)=i by omega,Nat.mod_eq_of_lt hi]
  · rw [Nat.mod_eq_sub_mod (by omega : n≤r+n-i),Nat.mod_eq_of_lt (by omega : r+n-i-n<n),
      show r+n-(r+n-i-n)=i+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]

theorem shiftInj (hr : r<n) (hi : i<n) (hj : j<n) (e : shift n r i=shift n r j) : i=j := by
  have eq := (invertShift hr hi).symm.trans ((congrArg (invert n r) e).trans (invertShift hr hj))
  have p := invertTwice (show 0<n from Nat.zero_lt_of_lt hi) hi
  have q := invertTwice (show 0<n from Nat.zero_lt_of_lt hi) hj
  rw [←p,←q]
  exact congrArg (invert n 0) (by simpa only [invert,Nat.zero_add] using eq)

theorem Tour.rotated (q : Tour A seed n u) (hr : r<n) :
    Tour A seed n (fun i => u (shift n r i)) := by
  have low (i) : shift n r i<n := Nat.mod_lt _ (by omega)
  refine ⟨q.size,?_,fun i j hi hj e => shiftInj hr hi hj (q.distinct _ _ (low i) (low j) e)⟩
  intro i hi
  rw [shiftNext hi]
  exact q.face _ (low _)

theorem Tour.reversed (q : Tour A seed n u) (reg : A.Regular) (hr : r<n) :
    Tour (flip A) seed n (fun i => u (invert n r i)) := by
  have low (i) : invert n r i<n := Nat.mod_lt _ (by omega)
  refine ⟨q.size,?_,?_⟩
  · intro i hi
    have e := q.face (invert n r ((i+1)%n)) (low _)
    rw [invertNext hr hi] at e
    exact tri_flip reg e.rot
  · intro i j hi hj e
    have h := q.distinct _ _ (low i) (low j) e
    exact (invertTwice hr hi).symm.trans ((congrArg (invert n r) h).trans (invertTwice hr hj))

def ranks (n : ℕ) (f : ℕ → ℕ) := (List.range n).map f
def rootKey (w : List ℕ) := w.foldl (fun u j => u*6+(j-3)) 0
def degreeWord (A : Hull27.Atlas) (n : ℕ) (u : ℕ → Hull27.Label) :=
  ranks n (fun i => (A.nbr (u i)).card)
def rearrange (w : List ℕ) (r : ℕ) (b : Bool) :=
  ranks w.length (fun j => w[roll w.length r b j]?.getD 0)
def Least (w : List ℕ) : Prop :=
  ∀ r, r<w.length → ∀ b, rootKey w ≤ rootKey (rearrange w r b)

theorem ranked (f : ℕ → ℕ) (hi : i<n) : (ranks n f)[i]?.getD 0 = f i := by
  simp [ranks,List.getElem?_eq_getElem,hi]

theorem rearranged (A : Hull27.Atlas) (u : ℕ → Hull27.Label) (hr : r<n) (b : Bool) :
    rearrange (degreeWord A n u) r b =
      degreeWord A n (fun i => u (roll n r b i)) := by
  have len : (degreeWord A n u).length=n := by simp [degreeWord,ranks]
  unfold rearrange
  rw [len]
  unfold degreeWord
  apply List.map_congr_left
  intro i _
  exact ranked _ (show roll n r b i<n by
    unfold roll; split <;> exact Nat.mod_lt _ (by omega))

theorem leastTour (G : Ground A t) (q : Tour A seed n u) :
    ∃ B v, (B=A ∨ B=flip A) ∧ Ground B t ∧ Tour B seed n v ∧ Least (degreeWord B n v) := by
  let R (k : ℕ) := ∃ B v, (B=A ∨ B=flip A) ∧ Ground B t ∧ Tour B seed n v ∧
    rootKey (degreeWord B n v)=k
  have e : ∃ k, R k := ⟨_,A,u,.inl rfl,G,q,rfl⟩
  obtain ⟨B,v,ori,g,d,val⟩ := Nat.find_spec e
  refine ⟨B,v,ori,g,d,?_⟩
  intro r hr b
  have lt : r<n := by simpa [degreeWord,ranks] using hr
  rw [val,rearranged B v lt b]
  apply Nat.find_min' e
  cases b with
  | false => exact ⟨B,_,ori,g,d.rotated lt,rfl⟩
  | true =>
    have rev : flip B=A ∨ flip B=flip A :=
      ori.elim (fun p => .inr (congrArg flip p)) (fun p => .inl ((congrArg flip p).trans (flip_flip A)))
    exact ⟨_,_,rev,g.mirror,d.reversed g.sphere.toRegular lt,rfl⟩

end
end T31.Search.Surface
