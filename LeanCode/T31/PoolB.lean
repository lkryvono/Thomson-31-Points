module
public import T31.CatalogueB
meta import T31Reader
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open G16 G16.Lanes G16.Speed
readBook16 "PoolB.bin"
namespace G16.ProdB
noncomputable def halves (i : Nat) := Speed.field (bif Nat.blt i 128 then (bif Nat.blt i 64 then (bif Nat.blt i 32 then (bif Nat.blt i 16 then Common16ExtBHalf0 else Common16ExtBHalf16) else (bif Nat.blt i 48 then Common16ExtBHalf32 else Common16ExtBHalf48)) else (bif Nat.blt i 96 then (bif Nat.blt i 80 then Common16ExtBHalf64 else Common16ExtBHalf80) else (bif Nat.blt i 112 then Common16ExtBHalf96 else Common16ExtBHalf112))) else (bif Nat.blt i 192 then (bif Nat.blt i 160 then (bif Nat.blt i 144 then Common16ExtBHalf128 else Common16ExtBHalf144) else (bif Nat.blt i 176 then Common16ExtBHalf160 else Common16ExtBHalf176)) else (bif Nat.blt i 224 then (bif Nat.blt i 208 then Common16ExtBHalf192 else Common16ExtBHalf208) else (bif Nat.blt i 240 then Common16ExtBHalf224 else Common16ExtBHalf240)))) 4736 (Nat.mod i 16)
noncomputable def extended (i : Nat) : Axes.Segment :=
  bif Nat.blt i 1905 then pool i else
    let a := halves (i-1905)
    ⟨pick a 4608 64, ⟨pick a 0 3072,pick a 3072 1536,0,0⟩,0,0⟩
noncomputable def whole : Trial.Program := {book with pool := extended, dim := 2149}
end G16.ProdB
