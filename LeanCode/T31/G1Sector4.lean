module
public import T31.SectorTrace
public import T31.Bought4
public import T31.DirectRows4
public import T31.StockLink4
public import T31.Wave4Shift
public import T31.Certificates.Lookup.Lookup4
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 22000
open G16 G16.Zone
namespace ProofGrid4
open G16.Bridge G16.Bridge.Markets G16.Production Clearing4

private theorem cap : Scope (capacity Pages4.sheet till) 0 33 :=
  tested (n:=33) _ rfl (by decide +kernel)

private theorem dataOK : Records track hue4 planes b axis till paper stamp limiter := by
  have E := entered.sheet
  refine ⟨fits,?_,proposed,?_,?_,rfl,?_,?_,?_,?_⟩
  · rw [E]; exact entered
  · rw [E]; rfl
  · rw [E]; rfl
  · rw [E]; exact cap
  · rw [E]; exact ray
  · rw [E]; exact mounted
  · rw [E]; exact bought

public theorem sector : Sectors (hue4.palette bin4 four) Keyed4.vault b paper.stock := by
  have a : Ask planes.seek four prices := by rw [pricesOK];exact seekOK
  exact dataOK.prove (by decide) bin4_lt (by decide) a lined
end ProofGrid4
