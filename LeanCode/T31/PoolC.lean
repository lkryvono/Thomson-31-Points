module
public import T31.CatalogueC
meta import T31Reader
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open G16 G16.Lanes G16.Speed
readBook16 "PoolC.bin"
namespace G16.ProdC
noncomputable def halves (i : Nat) := Speed.field (bif Nat.blt i 144 then (bif Nat.blt i 64 then (bif Nat.blt i 32 then (bif Nat.blt i 16 then Common16ExtCHalf0 else Common16ExtCHalf16) else (bif Nat.blt i 48 then Common16ExtCHalf32 else Common16ExtCHalf48)) else (bif Nat.blt i 96 then (bif Nat.blt i 80 then Common16ExtCHalf64 else Common16ExtCHalf80) else (bif Nat.blt i 112 then Common16ExtCHalf96 else (bif Nat.blt i 128 then Common16ExtCHalf112 else Common16ExtCHalf128)))) else (bif Nat.blt i 208 then (bif Nat.blt i 176 then (bif Nat.blt i 160 then Common16ExtCHalf144 else Common16ExtCHalf160) else (bif Nat.blt i 192 then Common16ExtCHalf176 else Common16ExtCHalf192)) else (bif Nat.blt i 240 then (bif Nat.blt i 224 then Common16ExtCHalf208 else Common16ExtCHalf224) else (bif Nat.blt i 256 then Common16ExtCHalf240 else (bif Nat.blt i 272 then Common16ExtCHalf256 else Common16ExtCHalf272))))) 4736 (Nat.mod i 16)
noncomputable def extended (i : Nat) : Axes.Segment :=
  bif Nat.blt i 1905 then pool i else
    let a := halves (i-1905)
    ⟨pick a 4608 64, ⟨pick a 0 3072,pick a 3072 1536,0,0⟩,0,0⟩
noncomputable def whole : Trial.Program := {book with pool := extended, dim := 2181}
end G16.ProdC
