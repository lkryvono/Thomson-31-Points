module
public import T31.Pilot.Join
@[expose] public section
noncomputable section
namespace T31.Search.Packed.Pilot.Dictionary
open T31.Net Wild
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

-- Cache short segments in the evaluator. Neither the file layout nor
-- the checker relies on order or uniqueness of the common dictionary.
def pick (w x i : Nat) : Nat :=
  let chunk := Nat.land (Nat.shiftRight x (Nat.mul w (Nat.mul (Nat.div i 128) 128)))
    (mask31 (Nat.mul w 128))
  Nat.land (Nat.shiftRight chunk (Nat.mul w (Nat.mod i 128))) (mask31 w)

theorem low (w x i b : Nat) (lt : b<w) :
    (pick w x i).testBit b = x.testBit (w*i+b) := by
  have cut : w*(i%128)+b < w*128 := by
    have le : w*(i%128+1) ≤ w*128 :=
      Nat.mul_le_mul_left _ (Nat.mod_lt i (by decide : 0<128))
    rw [Nat.mul_add,Nat.mul_one] at le
    omega
  have loc : w*(i/128*128)+(w*(i%128)+b)=w*i+b := by
    rw [←Nat.add_assoc,←Nat.mul_add,Nat.mul_comm (i/128),Nat.div_add_mod]
  have mask (k : Nat) : mask31 k=2^k-1 := by
    change (1 <<< k)-1=_
    rw [Nat.shiftLeft_eq,Nat.one_mul]
  change ((((x >>> (w*(i/128*128))) &&& mask31 (w*128)) >>> (w*(i%128))) &&&
      mask31 w).testBit b = _
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,mask,Nat.testBit_two_pow_sub_one,
    cut,lt,decide_true,Bool.and_true,loc]

def scan (w x y n hint : Nat) (m : Nat) : Bool :=
  Nat.rec (motive:=fun _ => Bool) true (fun i a =>
    let j := pick 24 hint i
    (Nat.ble (Nat.add j 1) n && Nat.beq (pick w x i) (pick w y j)) && a) m

def Sub (w x m y n : Nat) : Prop :=
  ∀ i, i<m → ∃ j, j<n ∧ ∀ b, b<w →
    x.testBit (w*i+b) = y.testBit (w*j+b)

theorem verified {w x y n hint m : Nat} (h : scan w x y n hint m=true) :
    Sub w x m y n := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    change ((Nat.ble (Nat.add (pick 24 hint m) 1) n &&
      Nat.beq (pick w x m) (pick w y (pick 24 hint m))) && scan w x y n hint m) = true at h
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    intro i hi
    by_cases q : i=m
    · subst i
      refine ⟨pick 24 hint m,h.1.1,fun b hb => ?_⟩
      rw [←low _ _ _ _ hb,h.1.2,low _ _ _ _ hb]
    exact ih h.2 i (by omega)

variable {o d : Offer}
def Stars (o : Offer) := Star.published (size o.nstars) (data o.stars)
def Faces (o : Offer) := printed o.faces o.nfaces

theorem stars (s : Sub 64 o.stars o.nstars d.stars d.nstars) :
    ∀ q f, Stars o q f → Stars d q f := by
  rintro _ _ ⟨i,hi,tag,rfl,rfl⟩
  obtain ⟨j,hj,b⟩ := s i hi
  refine ⟨j,hj,?_,?_,?_⟩
  · change d.stars.testBit (64*j+63)=true
    rw [←b 63 (by decide)]
    exact tag
  · apply fieldCongr
    intro l hl
    exact (b l (by omega)).symm
  · apply fieldCongr
    intro l hl
    rw [Nat.add_assoc,Nat.add_assoc]
    exact (b (29+l) (by omega)).symm

theorem faces (s : Sub 40 o.faces o.nfaces d.faces d.nfaces) :
    ∀ q f, Faces o q f → Faces d q f := by
  rintro _ _ ⟨i,hi,rfl,rfl⟩
  obtain ⟨j,hj,b⟩ := s i hi
  refine ⟨j,hj,?_,?_⟩
  · change readNat d.faces (40*j) 18 = readNat o.faces (40*i) 18
    rw [readEq,readEq]
    apply fieldCongr
    intro l hl
    exact (b l (by omega)).symm
  · unfold fee line
    rw [readEq,readEq]
    apply fieldCongr
    intro l hl
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact (b (18+l) (by omega)).symm

variable {t : Tables31} {Ω : Family}

theorem first (h : Sub 64 o.stars o.nstars d.stars d.nstars)
    (basis : P13 t Ω d) : P13 t Ω o := by
  intro T v p good l hl cs hn small q f bill
  apply basis T v p good l hl cs hn small q f
  intro c hc
  exact ⟨(bill c hc).1,stars h _ _ (bill c hc).2⟩

theorem second (h : Sub 40 o.faces o.nfaces d.faces d.nfaces) (rates : o.cost=d.cost)
    (basis : P16 t Ω d) : P16 t Ω o := by
  intro T v p good
  unfold TableOK
  rw [rates]
  intro total bill fit limit rows
  exact basis T v p good total bill fit limit (fun k hk => faces h _ _ (rows k hk))

end T31.Search.Packed.Pilot.Dictionary
end
