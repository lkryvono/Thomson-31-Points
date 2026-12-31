module
public import T31.Notices
public import T31.Stored4
public import T31.Stored5
public import T31.Token4
public import T31.Token5
import T31.G1Sector4
import T31.G1Sector5

/-!
The two sector tables that the contracts use. `sec4` and `sec5` say that each of them contains all sectors
that occur in the hull of a minimizer.
-/

namespace G16.Bridge
open Production Markets
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 22000
private theorem v4 :
    ∃ m, Sectors (hue4.palette bin4 four) m Clearing4.b Clearing4.paper.stock :=
  ⟨_,ProofGrid4.sector⟩
private theorem v5 :
    ∃ m, Sectors (hue5.palette bin5 five) m Clearing5.b Clearing5.paper.stock :=
  ⟨_,ProofGrid5.sector⟩
public theorem sec4 :
    ∃ m, Sectors (hue4.palette bin4 four) m Clearing4.b Clearing4.paper.stock := v4
public theorem sec5 :
    ∃ m, Sectors (hue5.palette bin5 five) m Clearing5.b Clearing5.paper.stock := v5
end G16.Bridge
