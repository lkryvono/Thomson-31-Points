module
public import T31.Plain
public import T31.LabelClose

@[expose] public section
noncomputable section
namespace T31.Labels.Plain
set_option maxRecDepth 12000
open Finset Face CaseGeometry
set_option maxHeartbeats 600000
variable (p : Table) (c : Cert)

theorem opposite {n : ℕ} (h : n < 9) : digit (8-n) = neg (digit n) :=
  by interval_cases n <;> rfl
theorem edge_ok (j k : ℕ) :
    useEdge c j k < 9 ∧ digit (useEdge c j k) = (guide p c).arrow j k := by
  unfold Guide.arrow guide useEdge
  split
  · exact ⟨Nat.mod_lt _ (by decide),rfl⟩
  · split
    · exact ⟨by omega,opposite (Nat.mod_lt _ (by decide))⟩
    · exact ⟨by decide,rfl⟩
include p in
theorem label_ok (i j k : ℕ) :
    z c i j k < 72 ∧ z c i j k / 9 = tag c i ∧ z c i j k % 9 = useEdge c j k := by
  have t : tag c i < 8 := Nat.mod_lt _ (by decide)
  have e := (edge_ok p c j k).1
  unfold z
  omega

def choice (t : Trio) : Atom := ⟨z c t.i t.j t.k,z c t.j t.k t.i,z c t.k t.i t.j,1⟩

theorem no_penalty (i j k : ℕ) :
    penalty p.rates (guide p c) i j k (count p.rates start (z c i j k) 1) = 0 := by
  have l := label_ok p c i j k
  have d := (edge_ok p c j k).2
  simp only [penalty,count,l.2.1,l.2.2,d,start,inc,blank,debit,Table.rates,guide]
  simp

theorem singleton_gain (t : Trio) :
    gain p.rates (guide p c) t (sum p.rates [choice c t]) =
      (charge p c t:ℤ) - Int.ofNat (offset*10000000000) := by
  simp only [gain,sum,choice,no_penalty]
  simp only [charge,Table.rates,guide,z,Int.ofNat_eq_natCast]
  push_cast
  ring

private theorem offset_shift (x y n k : ℕ) (u : ℤ) (e : u = ↑x - Int.ofNat k) :
    Int.ofNat (x+y) - Int.ofNat ((n+1)*k) = u + (Int.ofNat y - Int.ofNat (n*k)) := by
  simp only [e,Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  ring

theorem total_step (t : Trio) (l : List Trio) :
    net p c (t::l) = gain p.rates (guide p c) t (sum p.rates [choice c t]) + net p c l :=
  offset_shift (charge p c t) (total p c l) l.length (offset*10000000000) _ (singleton_gain p c t)
end T31.Labels.Plain

-- The local theorem audit includes private lemmas.
