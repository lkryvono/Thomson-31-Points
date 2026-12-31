module
public import T31.Certificates.Raw.Raw16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed CAP Face Face.P16
noncomputable section

def offset (U o : ℕ) := Nat.shiftRight U (Nat.mul 96 o)
def matchCol (n T U j k : ℕ) :=
  Nat.beq (F.col n T (base j) 4) (F.col n U (base k) 4) &&
  Nat.beq (F.col n T (Nat.add (base j) 4) 4) (F.col n U (Nat.add (base k) 4) 4)
def reindex (n T m U o a b c : ℕ) :=
  let Z := offset U o
  Nat.ble (o+n) m && Nat.beq (F.col n T 0 48) (F.col n Z 0 48) &&
    matchCol n T Z 0 a && matchCol n T Z 1 b && matchCol n T Z 2 c
def Agree (x y j k : ℕ) := low x j = low y k ∧ upperNib x j = upperNib y k

variable {n T m U o a b c i j k : ℕ}
theorem at_offset (U o i : ℕ) : row (offset U o) i = row U (o+i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  change (slot 96 (U >>> (96*o)) i).testBit k = (slot 96 U (o+i)).testBit k
  rw [slot_bit,slot_bit,Nat.testBit_shiftRight,show 96*o+(96*i+k) = 96*(o+i)+k by omega]

theorem col_read {p q w : ℕ} (a : p+w≤96) (b : q+w≤96)
    (h : F.col n T p w = F.col n U q w) (hi : i<n) :
    cut (row T i) p w = cut (row U i) q w := by
  rw [col T a,col U b] at h
  have t := congrArg (fun x => slot 96 x i) h
  have e : 2^w ≤ (2:ℕ)^96 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [slot_packSum _ _ _ (fun _ _ => (cut_lt ..).trans_le e) _ hi,
      slot_packSum _ _ _ (fun _ _ => (cut_lt ..).trans_le e) _ hi] at t
  exact t

theorem matchCol.read (hj : j<3) (hk : k<3) (z : matchCol n T U j k = true) (hi : i<n) :
    Agree (row T i) (row U i) j k := by
  simp only [matchCol,Bool.and_eq_true,Nat.beq_eq] at z
  have e (w : ℕ) (h : w<3) : base w + 4 ≤ 96 ∧ Nat.add (base w) 4 + 4 ≤ 96 := by
    change 48+w*8+4 ≤ 96 ∧ 48+w*8+4+4 ≤ 96
    omega
  exact ⟨col_read (e _ hj).1 (e _ hk).1 z.1 hi,col_read (e _ hj).2 (e _ hk).2 z.2 hi⟩

theorem reindex.read (ha : a<3) (hb : b<3) (hc : c<3)
    (h : reindex n T m U o a b c = true) (hi : i<n) :
    o+i<m ∧ word (row T i) = word (row U (o+i)) ∧
    Agree (row T i) (row U (o+i)) 0 a ∧ Agree (row T i) (row U (o+i)) 1 b ∧
    Agree (row T i) (row U (o+i)) 2 c := by
  simp only [reindex,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨l,w⟩,x⟩,y⟩,z⟩ := h
  rw [← at_offset]
  exact ⟨by omega,col_read (by decide : 0+48≤96) (by decide : 0+48≤96) w hi,
    matchCol.read (by decide) ha x hi,matchCol.read (by decide) hb y hi,
    matchCol.read (by decide) hc z hi⟩

def due (s : Scheme) (x j : ℕ) := Face.P16.side (s.W x) (s.T x) s.p (s.code x j)
def Uniform (s : Scheme) := ∀ x y j k, j<3 → k<3 → Agree x y j k → due s x j = due s y k

theorem natural_uniform (p : Price) (w : Wt) (t : Tr) : Uniform (natural p w t) := by
  intro x y j k _ _ e
  simp only [due,natural,edge,e.1,e.2]

theorem folded_uniform (p : Price) (w : Wt) (t : Tr) : Uniform (folded p w t) := by
  intro x y j k hj hk e
  funext r u v
  simp only [due,Face.P16.side,folded,Face.P16.corner,route,show 10*j/9=j by omega,show 10*j%9=j by omega,
    show 10*k/9=k by omega,show 10*k%9=k by omega,e.1,e.2]
end
end T31.Lanes
