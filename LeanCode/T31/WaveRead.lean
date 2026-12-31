module
public import T31.Wave4
public import T31.Receipt

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Cert.Wave
noncomputable section
def strip (d : Data) (t : Tables) (hint : Nat → Nat) (k : Nat) :=
   endR d k t.span (hint (Nat.add (Nat.add (Nat.mul 128 (Nat.sub d.k 1)) 1) k)) &&
   every (fun j => bindN (Nat.add (Nat.mul k 128) j) fun i =>
     fixedR (t.mesh i) (hint i) && col d k j t.mesh t.span) 129

def batch (d : Data) (t : Tables) (hint : Nat → Nat) (l n : Nat) :=
   every (fun i => strip d t hint (Nat.add l i)) n

theorem append {d : Data} {t : Tables} {hint : Nat → Nat} {n : Nat}
    (l : strip d t hint n = true) (r : batch d t hint 0 n = true) :
     batch d t hint 0 (n+1) = true := by
   unfold batch
   rw [every,show Nat.add 0 n = n from Nat.zero_add n]
   exact Bool.and_eq_true_iff.mpr ⟨l,r⟩
end
end Cert.Wave
