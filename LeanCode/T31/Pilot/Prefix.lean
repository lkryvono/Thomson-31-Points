module
public import T31.Pilot.Wheel
@[expose] public section
noncomputable section
namespace T31.Search.Packed.Pilot.Prefix
open Wheel
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def allowed := [4,5,6,7,8]
def push (t : Tables31) (d : Nat) : Tables31 :=
  ⟨if d=4 then t.d4-1 else t.d4,if d=5 then t.d5-1 else t.d5,
   if d=6 then t.d6-1 else t.d6,if d=7 then t.d7-1 else t.d7,
   if d=8 then t.d8-1 else t.d8⟩

def takeStep (acc x : Nat) := acc*6+(x-3)
theorem mono (u v : List Nat) (len : u.length=v.length)
    (bound : ∀ i∈u, i≤8) {a b : Nat} (h : a<b) :
    u.foldl takeStep a < v.foldl takeStep b := by
  induction u generalizing v a b with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => simp at len
    | cons y v =>
      rw [List.foldl_cons,List.foldl_cons]
      apply ih v (by simpa using len) (fun i z => bound i (List.mem_cons_of_mem _ z))
      have := bound x (List.mem_cons_self ..)
      unfold takeStep
      omega

theorem smallest (x : Nat) (u : List Nat) (bound : ∀ i∈x::u, i∈allowed)
    (ok : unique (x::u)=true) : ∀ i∈x::u, x≤i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := List.getElem_of_mem hi
  have cmp := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp ok k (List.mem_range.mpr hk))).1
  have ord := of_decide_eq_true cmp
  let v := turn (x::u) k false
  have start : v[0]?=some i := by
    simp [v,turn]
    rw [Nat.mod_eq_of_lt (show k<u.length+1 from hk),List.getElem?_eq_getElem hk,h]
    rfl
  have len : v.length=(x::u).length := by simp [v,turn]
  change key (x::u) ≤ key v at ord
  have vv : ∀ z∈v, z≤8 := by
    intro z hz
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hz
    have g : (k+m)%(x::u).length < (x::u).length := Nat.mod_lt _ (by simp)
    simp only [Bool.false_eq_true,if_false,List.getElem?_eq_getElem g,Option.getD_some]
    have top (b : Nat) (h : b∈allowed) : b≤8 := by simp [allowed] at h;omega
    exact top _ (bound _ (List.getElem_mem g))
  clear_value v
  cases v with
  | nil => simp at start
  | cons j v =>
    simp at start
    subst j
    have bj := bound i hi
    have bi : 4≤i := by simp [allowed] at bj;omega
    apply Classical.byContradiction
    intro no
    apply Nat.not_lt_of_ge ord
    change v.foldl takeStep (takeStep 0 i)<u.foldl takeStep (takeStep 0 x)
    refine mono v u (by simpa using len) ?_ (by unfold takeStep;omega)
    intro l hl
    exact vv _ (List.mem_cons_of_mem _ hl)

def size (t : Tables31) (w : List Nat) :=
  ∀ i∈allowed, (w.filter (· == i)).length ≤ classCount t i

theorem quota (t : Tables31) (x : Nat) (w : List Nat) (ok : size t (x::w)) :
    size (push t x) w := by
  intro i hi
  have h := ok i hi
  rw [List.filter_cons] at h
  simp [allowed] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;>
    simp only [classCount,push,beq_iff_eq] at h ⊢ <;> split at h <;>
    split <;> first | contradiction | exact h | (simp only [List.length_cons] at h;omega)

def loop (n first : Nat) (t : Tables31) (q : List Nat) : Nat → List Ticket
  | 0 => if unique q.reverse then [(key q.reverse,header n q.reverse)] else []
  | k+1 => allowed.flatMap fun i =>
    if first≤i ∧ 0<classCount t i then loop n (if first=0 then i else first) (push t i) (i::q) k else []

def start (t : Tables31) (n : Nat) := loop n 0 (push t n) [] n

theorem found (n : Nat) (w : List Nat) (t : Tables31) (q : List Nat) (first : Nat)
    (bound : ∀ x∈w, x∈allowed) (fit : size t w)
    (ok : unique (q.reverse++w)=true)
    (all : ∀ x∈w, first≤x) (empty : first=0 → q=[]) :
    (key (q.reverse++w),header n (q.reverse++w)) ∈ loop n first t q w.length := by
  induction w generalizing first t q with
  | nil => simp only [List.append_nil] at ok; simp [loop,ok]
  | cons x w ih =>
    have hx := bound x (List.mem_cons_self ..)
    have pos : 0<classCount t x := by
      have := fit x hx
      simp only [List.filter_cons,beq_self_eq_true,if_true,List.length_cons] at this
      omega
    rw [List.length_cons,loop,List.mem_flatMap]
    refine ⟨x,hx,?_⟩
    rw [if_pos ⟨all x (List.mem_cons_self ..),pos⟩]
    rw [show q.reverse++x::w=(x::q).reverse++w by simp]
    apply ih (push t x) (x::q) _ (fun i h => bound i (List.mem_cons_of_mem _ h)) (quota _ _ _ fit)
    · simpa using ok
    · intro i h
      split
      · rename_i e
        have u := empty e
        subst q
        simp at ok
        exact smallest x w bound ok i (List.mem_cons_of_mem _ h)
      · exact all i (List.mem_cons_of_mem _ h)
    · simp [allowed] at hx
      split <;> intro <;> omega

theorem covered (t : Tables31) (n : Nat) (w : List Nat) (hw : w.length=n)
    (bound : ∀ g∈w, g∈allowed) (fit : fits t n w=true) (ok : unique w=true) :
    (key w,header n w)∈start t n := by
  have h : size t (n::w) := fun i hi => of_decide_eq_true (List.all_eq_true.mp fit i hi)
  have f := found n w (push t n) [] 0 bound (quota _ _ _ h) ok (fun _ _ => Nat.zero_le _) (fun _ => rfl)
  rw [hw] at f
  exact f
end T31.Search.Packed.Pilot.Prefix
end
