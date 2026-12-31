module
public import T31.SectorTrace
public import T31.Bought5
public import T31.DirectRows5
public import T31.StockLink5
public import T31.Wave5Shift
public import T31.Certificates.Lookup.Lookup5
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 22000
open G16 G16.Zone
namespace ProofGrid5
open G16.Bridge G16.Bridge.Markets G16.Production Clearing5

private theorem cap : Scope (capacity Pages5.sheet till) 0 57 :=
  tested (n:=57) _ rfl (by decide +kernel)

private theorem dataOK : Records track hue5 planes b axis till paper stamp limiter := by
  have E := entered.sheet
  refine ⟨fits,?_,proposed,?_,?_,rfl,?_,?_,?_,?_⟩
  · rw [E]; exact entered
  · rw [E]; rfl
  · rw [E]; rfl
  · rw [E]; exact cap
  · rw [E]; exact ray
  · rw [E]; exact mounted
  · rw [E]; exact bought

public theorem sector : Sectors (hue5.palette bin5 five) Keyed5.vault b paper.stock := by
  have a : Ask planes.seek five prices := by rw [pricesOK];exact seekOK
  exact dataOK.prove (by decide) bin5_lt (by decide) a lined
end ProofGrid5
