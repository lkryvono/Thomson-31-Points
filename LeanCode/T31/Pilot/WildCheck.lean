module
public import T31.WildContract
public import T31.Pilot.Dictionary
@[expose] public section
noncomputable section
namespace T31.Search.Packed.Wild.Settle.Check
open T31.Search.Packed.Pilot
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 32000

def choices (i : Nat) := if i=6 then [2,3] else [i]

def allCodes (x : Nat) :=
  if x=49 then [14,21] else
  (choices (x/7)).flatMap fun a => (choices (x%7)).map fun b => 6*a+b

theorem inChoices {x a : Nat} (h : allows x a) (lt : a<6) : a∈choices x := by
  unfold allows at h
  simp only [choices]
  split <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;> omega

theorem inCodes {x a : Nat} (h : Fits x a) (lt : a<36) : a∈allCodes x := by
  unfold Fits at h
  unfold allCodes
  split
  next e =>
    rw [if_pos e] at h
    simpa using h
  next e =>
    rw [if_neg e] at h
    refine List.mem_flatMap.mpr ⟨a/6,inChoices h.2.1 (by omega),?_⟩
    exact List.mem_map.mpr ⟨a%6,inChoices h.2.2 (by omega),Nat.div_add_mod _ _⟩

def exactCheck (stride key value : Nat) : Bool :=
  let x := key%64
  let y := key/64%64
  let z := key/4096
  (allCodes x).all fun a => (allCodes y).all fun b => (allCodes z).all fun c =>
    decide (1000*((value:ℤ)-stride) + B (a/6)+B (b/6)+B (c/6) ≤
      Fold31.sample.raw a b c + Fold31.add + 1000*(corr x a b c + corr y b c a + corr z c a b))

theorem certify {stride key value : Nat}
    (h : exactCheck stride key value = true) : Good stride key value := by
  intro x y z xy yz hz k a b c ha hb hc xa yb zc
  change x+64*(y+64*z)=key at k
  have xx : key%64=x := by omega
  have yy : key/64%64=y := by omega
  have zz : key/4096=z := by omega
  unfold exactCheck at h
  dsimp only at h
  rw [xx,yy,zz] at h
  have i := List.all_eq_true.mp h _ (inCodes xa ha)
  have j := List.all_eq_true.mp i _ (inCodes yb hb)
  exact of_decide_eq_true (List.all_eq_true.mp j _ (inCodes zc hc))

def slab (z stride first n : Nat) :=
  (List.range n).all fun j =>
    exactCheck stride (rawKey (line z (first+j))) (fee (line z (first+j)))

def Checked (z stride first n : Nat) : Prop :=
  ∀ i, first ≤ i → i<first+n → Good stride (rawKey (line z i)) (fee (line z i))

theorem piece {z stride first n : Nat} (h : slab z stride first n=true) :
    Checked z stride first n := by
  intro i low hi
  have u := List.all_eq_true.mp h (i-first) (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le low] at u
  exact certify u

theorem join {z stride first m n : Nat}
    (l : Checked z stride first m) (r : Checked z stride (first+m) n) :
    Checked z stride first (m+n) := by
  intro i low hi
  by_cases k : i<first+m
  · exact l i low k
  exact r i (by omega) (by omega)

theorem lines {z stride n : Nat} (h : Checked z stride 0 n) :
    ∀ k f, printed z n k f → Good stride k f := by
  rintro _ _ ⟨i,hi,rfl,rfl⟩
  exact h i (Nat.zero_le _) (by omega)

theorem applyLines {a d : Offer}
    (h : Checked d.faces d.cost.stride 0 d.nfaces)
    (matchOK : Dictionary.Sub 40 a.faces a.nfaces d.faces d.nfaces)
    (scale : a.cost.stride=d.cost.stride) :
    ∀ k f, printed a.faces a.nfaces k f → Good a.cost.stride k f := by
  rw [scale]
  exact fun k f p => lines h k f (Dictionary.faces matchOK _ _ p)

end T31.Search.Packed.Wild.Settle.Check
end
