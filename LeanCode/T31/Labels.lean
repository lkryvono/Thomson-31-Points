module
meta import T31Reader
public import T31.InitPass

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed

def assigned (T : Target) (i n : Nat) (u : Sweep) (j : Nat) :=
  if j<n ∧ (T.deg j=8 ∨ bit (u.lab (T.deg j)) i j=true) then T.deg j else 0
def ceilingAt (lab : Nat → Nat) (i mask j : Nat) :=
  if lab j=0 then (if bit mask i j then 6 else 7) else lab j
def belowQuota (t : Tables31) (lab : Nat → Nat) (n g : Nat) :=
  ((List.range n).filter (fun j => lab j == g)).length < classCount t g

def CapInside (p : Row) (v : View) := ∀ j, j<31 → v.n≤j → ¬test (p .cap6) j
def Trusted (T : Target) (lab : Nat → Nat) (n : Nat) :=
  ∀ j, lab j≠0 → j<n ∧ lab j=T.deg j

variable {T : Target} {t : Tables31} {i j g n k : Nat} {u : Sweep} {lab : Nat → Nat}

theorem truthful (T : Target) (i n : Nat) (u : Sweep) : Trusted T (assigned T i n u) n := by
  intro j hit
  rw [assigned] at hit ⊢
  split at hit
  next q => exact ⟨q.1,if_pos q⟩
  next => contradiction

theorem pendingLabel (s : Marked T i n u) (n31 : n≤31) (hj : j<n) :
    assigned T i n u j=0 ↔ bit u.rem i j=true := by
  have sm := Nat.lt_of_lt_of_le hj n31
  obtain ⟨lo,hi⟩ := T.degrees _ sm
  rw [s.pending _ (by omega),assigned]
  by_cases q : T.deg j=8
  · simp [hj,q]
  have low : T.deg j≤7 := by omega
  have ne : T.deg j≠0 := by omega
  cases e : bit (u.lab (T.deg j)) i j <;> simp [e,hj,q,low,ne]

theorem pendingQuota (p : Quotas T t) (h : Trusted T lab n) (n31 : n≤31) (hj : j<31)
    (open' : n≤j ∨ lab j=0) : belowQuota t lab n (T.deg j) := by
  let g := T.deg j
  let row := (List.range n).filter (fun x => lab x == g)
  obtain ⟨lo,hi⟩ := T.degrees _ hj
  have pos : 4≤g := lo
  have outside : j ∉ row := by
    intro k
    unfold row at k
    rw [List.mem_filter,List.mem_range,beq_iff_eq] at k
    omega
  have nd : (j::row).Nodup := List.nodup_cons.mpr ⟨outside,List.nodup_range.filter _⟩
  have sub : j::row ⊆ basket T g := by
    intro x hx
    rw [basket,List.mem_filter,List.mem_range,beq_iff_eq]
    rcases List.mem_cons.mp hx with rfl|e
    · exact ⟨hj,rfl⟩
    · change x ∈ (List.range n).filter (fun x => lab x == g) at e
      rw [List.mem_filter,List.mem_range,beq_iff_eq] at e
      exact ⟨by omega,(h x (by omega)).2.symm.trans e.2⟩
  change row.length < classCount t (T.deg j)
  rw [←p.total _ lo hi]
  exact nd.length_le_of_subset sub

theorem matchLabel (s : Marked T i n u) (n31 : n≤31) (lo : 4≤g) (hg : g≤7) :
    assigned T i n u j=g ↔ j<32 ∧ bit (u.lab g) i j=true := by
  constructor
  · intro eq
    have ne : assigned T i n u j≠0 := by omega
    obtain ⟨jn,y⟩ := truthful T i n u j ne
    have degree : T.deg j=g := y.symm.trans eq
    rw [assigned,degree] at eq
    split at eq
    next q => exact ⟨by omega,q.2.resolve_left (by omega)⟩
    next => omega
  · rintro ⟨hj,b⟩
    obtain ⟨old,q⟩ := s.label _ lo hg _ hj b
    rw [assigned,q,if_pos ⟨old,.inr b⟩]

theorem matchEight (n31 : n≤31) :
    assigned T i n u j=8 ↔ j<n ∧ T.deg j=8 := by
  constructor
  · intro eq
    obtain ⟨jn,y⟩ := truthful T i n u j (by omega)
    exact ⟨jn,y.symm.trans eq⟩
  · rintro ⟨jn,y⟩
    rw [assigned,y,if_pos ⟨jn,.inl rfl⟩]
end T31.Search.Packed
