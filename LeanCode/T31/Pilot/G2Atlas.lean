module
public import T31.Pilot.G2Spoke
@[expose] public section
noncomputable section
namespace G16.Bridge.Check
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census Finset
open T31.Search.Surface.Invoice Production Receipt31
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {D : Atlas} {d x v k n : ℕ}

def select (D : Atlas) (d x v : ℕ) :=
  let j := Nat.mod v 65536
  let r := Nat.div v 65536
  bif Nat.beq j 65535 then Nat.blt r (d+4) && Nat.beq (d+digit x r) 0
  else bif Nat.beq j 65534 then Nat.blt r (d+4) &&
    Nat.beq (digit x r+digit x ((r+1)%(d+4))) 0
  else bif Nat.beq j 65533 then
    Nat.blt (r/16) (r%16) && Nat.ble (r%16) (d+4) &&
    Nat.beq (atR d x (r/16)) 4 && Nat.beq (atR d x (r%16)) 4
  else Nat.blt j D.size && pin (D.row j) fun u =>
    Nat.beq (center u) d &&
    T31.Lanes.every (fun i => Nat.beq (letter u i) (digit x ((r+i)%(d+4)))) (d+7)

def Located (D : Atlas) (d x : ℕ) :=
  ∃ j<D.size, center (D.row j)=d ∧ ∃ r, ∀ i<d+7,
    letter (D.row j) i = digit x ((r+i)%(d+4))
theorem located (p : Possible d x) (h : select D d x v=true) : Located D d x := by
  unfold select at h
  dsimp only at h
  by_cases a65535 : Nat.beq (Nat.mod v 65536) 65535=true
  · simp only [a65535,cond_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
    exact False.elim ((p.spokes _ h.1).ne' h.2)
  simp only [Bool.eq_false_iff.mpr a65535,cond_false] at h
  by_cases a65534 : Nat.beq (Nat.mod v 65536) 65534=true
  · simp only [a65534,cond_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
    exact False.elim ((p.rim _ h.1).ne' h.2)
  simp only [Bool.eq_false_iff.mpr a65534,cond_false] at h
  by_cases a65533 : Nat.beq (Nat.mod v 65536) 65533=true
  · simp only [a65533,cond_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at h
    exact False.elim (p.pair _ _ h.1.1.1 h.1.1.2 h.1.2 h.2)
  simp only [Bool.eq_false_iff.mpr a65533,cond_false] at h
  simp only [pin_eq,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
  exact ⟨_,h.1,h.2.1,v/65536,fun i hi => Nat.beq_eq.mp (T31.Lanes.all_true h.2.2 i hi)⟩

def interval (P : ℕ → Prop) (k n : ℕ) := ∀ j, k≤j → j<k+n → P j

theorem join {p : ℕ → Prop} {k n b m : ℕ}
    (cut : b=k+n) 
    (a : interval p k n) (c : interval p b (m-n)) : interval p k m := by
  intro i l u
  by_cases lo : i<b
  · exact a i l (by omega)
  · exact c i (by omega) (by omega)

def localCheck (D : Atlas) (d k n z : ℕ) :=
  T31.Lanes.every (fun i => pin (k+i) fun a => pin (Speed.field z 24 i) (select D d a)) n
theorem stretch (k n : ℕ) {z : ℕ} (h : localCheck D d k n z=true) :
    interval (fun x => Possible d x → Located D d x) k n := by
  intro i l u p
  unfold localCheck at h
  have b := T31.Lanes.all_true h (i-k) (by omega)
  simp only [pin_eq,Nat.add_sub_of_le l] at b
  exact located p b

def frequency (D : Atlas) (j : ℕ) :=
  ∀ q<5, (D.hist q (tallyAt (D.row j) q)).testBit j = true
def censusBlock (D : Atlas) (k n : ℕ) :=
  T31.Lanes.every (fun a => pin (k+a) fun j => pin (D.row j) fun u =>
    T31.Lanes.every (fun q => (D.hist q (tallyAt u q)).testBit j) 5) n
theorem counted (k n : ℕ) (h : censusBlock D k n=true) : interval (frequency D) k n := by
  intro i l u
  unfold censusBlock at h
  have b := T31.Lanes.all_true h (i-k) (by omega)
  simp only [pin_eq,Nat.add_sub_of_le l] at b
  exact T31.Lanes.all_true b

def options (f : ℕ → ℕ) : ℕ → ℕ
 | 0 => f 0
 | b+1 => options f b ||| f (b+1)
def required (D : Atlas) (key : ℕ) :=
  let mask := fun q => options (D.hist q) (Ledger15.multiplicity key q)
  mask 0 &&& mask 1 &&& mask 2 &&& mask 3 &&& mask 4

theorem bit {b t j : ℕ} {f : ℕ → ℕ} (l : t≤b) (ok : (f t).testBit j=true) :
    (options f b).testBit j=true := by
  induction b with
  | zero => obtain rfl : t=0 := (by omega); exact ok
  | succ b ih =>
    rw [options,Nat.testBit_or]
    rcases Nat.eq_or_lt_of_le l with rfl|u
    · simp [ok]
    · simp [ih (by omega)]

structure Universal (D : Atlas) : Prop where
  find : ∀ d<5, interval (fun x => Possible d x → Located D d x) 0 (5^(d+4))
  count : interval (frequency D) 0 D.size

variable {Y : Config} {A : Faceted Y}
theorem hit (u : Universal D) (a : Actual A) (i : T31.Label) :
    ∃ j v, Seen A i (D.row j) v ∧ (required D (index A)).testBit j=true := by
  obtain ⟨w,ok⟩ := wheel_exists a.ready i
  have p := possible a ok
  obtain ⟨j,l,c,r,e⟩ := u.find _ p.mid _ (Nat.zero_le _) (by rw [zero_add]; exact p.bound) p
  have d : color A i+4=deg A i := Nat.sub_add_cancel (a.ready.four i)
  have s : Seen A i (D.row j) (fun k => w (r+k)) := by
    refine ⟨roll a.ready ok r,c,by rw [c,d],?_⟩
    intro k h
    rw [e k (by omega),d,(digits (f:=fun h => color A (w h))
      (fun z => (Ledger15.palette_color a.ready a.max a.eight).range _) (deg A i)).2 _
      (Nat.mod_lt _ (by omega)),ok.wrap]
  have z := u.count j (Nat.zero_le _) (by rwa [zero_add])
  have b (q : ℕ) (hq : q<5) :=
    bit (f:=D.hist q) (fits a s q hq) (z q hq)
  refine ⟨j,_,s,?_⟩
  simp only [required,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨⟨⟨b 0 (by decide), b 1 (by decide)⟩, b 2 (by decide)⟩, b 3 (by decide)⟩, b 4 (by decide)⟩

end G16.Bridge.Check
end
