module
meta import T31Reader
public import T31.Quota
public import T31.After

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed

def basket (T : Target) (g : Nat) :=
  (List.range 31).filter (fun j => T.deg j == g)
def amount (i x : Nat) := (List.range 32).filter (bit x i ·)
structure Quotas (T : Target) (t : Tables31) : Prop where
  prof : Profile t
  total : ∀ g, 4≤g → g≤8 → (basket T g).length = classCount t g

def SoundSet (T : Target) (i x g : Nat) :=
  ∀ j, j<32 → bit x i j = true → j<31 ∧ T.deg j=g

variable {i j g x w : Nat} {t : Tables31} {T : Target}

theorem SoundSet.sub (p : SoundSet T i x g) : amount i x ⊆ basket T g := by
  intro j hj
  rw [amount,List.mem_filter,List.mem_range] at hj
  rw [basket,List.mem_filter,List.mem_range,beq_iff_eq]
  exact p j hj.1 hj.2

theorem SoundSet.within (p : SoundSet T i x g) (q : Quotas T t) (h : 4≤g) (a : g≤8) :
    (amount i x).length ≤ classCount t g := by
  rw [←q.total g h a]
  exact List.Nodup.length_le_of_subset (List.nodup_range.filter _) p.sub

theorem SoundSet.space (p : SoundSet T i x g) (q : Quotas T t) (hj : j<31)
    (degree : T.deg j=g) (free : bit x i j=false) :
    (amount i x).length < classCount t g := by
  obtain ⟨hl,hu⟩ := T.degrees _ hj
  rw [←q.total g (by omega) (by omega)]
  have nd : (j::amount i x).Nodup := by
    simp only [List.nodup_cons,amount,List.mem_filter,free,Bool.false_eq_true,and_false,not_false_eq_true,
      true_and]
    exact List.nodup_range.filter _
  suffices j::amount i x ⊆ basket T g from nd.length_le_of_subset this
  intro k hk
  rcases List.mem_cons.mp hk with rfl|b
  · rw [basket,List.mem_filter,List.mem_range,beq_iff_eq]
    exact ⟨hj,degree⟩
  · exact p.sub b

theorem countFits (w x : Nat) : FitsWord w (count w x) := by
  have sm : 65535 + 65535 < 4294967296 := by decide
  apply Nat.lt_of_le_of_lt _ (repeatSmall w sm)
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.and_le_right) (Nat.and_le_right)

theorem roomBit (p : Profile t) (hi : i<w) (hj : j<32) (x g : Nat) :
    bit (over w (ones31 w * classCount t g) (count w x)) i j = true ↔
      (amount i x).length < classCount t g := by
  have sm := p.bound g
  have m : classCount t g < 4294967296 := by omega
  have z : Small w (ones31 w * classCount t g) := by
    intro k hk
    rw [laneRepeat hk m]
    omega
  rw [testOver hi hj (repeatSmall _ m) z (countSmall _ _),laneRepeat hi m,
    popExact hi,decide_eq_true_eq]
  rfl

theorem spentBit (p : Profile t) (hi : i<w) (hj : j<32) (x g : Nat) :
    bit (over w (count w x) (ones31 w * classCount t g)) i j = true ↔
      classCount t g < (amount i x).length := by
  have sm := p.bound g
  have m : classCount t g < 4294967296 := by omega
  have z : Small w (ones31 w * classCount t g) := by
    intro k hk
    rw [laneRepeat hk m]
    omega
  rw [testOver hi hj (countFits _ _) (countSmall _ _) z,laneRepeat hi m,
    popExact hi,decide_eq_true_eq]
  rfl

end T31.Search.Packed
