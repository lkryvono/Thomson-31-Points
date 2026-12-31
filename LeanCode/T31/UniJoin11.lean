module
import all T31.UniData11
import all T31.Certificates.UniPage.UniPage11_025
import all T31.Certificates.UniPage.UniPage11_027
import all T31.Certificates.UniPage.UniPage11_028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 620
open T31.Node.Red Node10 Cert
noncomputable def uni11 : ℕ → TreeU := fun i =>
  bif Nat.beq i 0 then a0_0 else bif Nat.beq i 1 then a0_1 else a0_2
theorem book11 {d : Data} (K : d.kn=stub.kn) (N : d.k=stub.k) :
    ∀ i, i<3 → book d (uni11 i) 0 i = true := by
  intro i hi
  rw [book_swap K N]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact proofPage11_0_0
  · exact proofPage11_0_1
  · exact proofPage11_0_2
