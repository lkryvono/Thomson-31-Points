module
public import T31.CatalogueA
meta import T31Reader
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open G16 G16.Lanes G16.Speed
readBook16 "PoolA.bin"
namespace G16.ProdA
noncomputable def halves (i : Nat) := Speed.field (bif Nat.blt i 16 then Common16ExtAHalf0 else Common16ExtAHalf16) 4736 (Nat.mod i 16)
noncomputable def extended (i : Nat) : Axes.Segment :=
  bif Nat.blt i 1905 then pool i else
    let a := halves (i-1905)
    ⟨pick a 4608 64, ⟨pick a 0 3072,pick a 3072 1536,0,0⟩,0,0⟩
noncomputable def whole : Trial.Program := {book with pool := extended, dim := 1937}
end G16.ProdA
