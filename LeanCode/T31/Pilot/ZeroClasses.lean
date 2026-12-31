module
public import T31.Pilot.Zero
public import T31.Certificates.Pilot.ClearedD0_0_0
public import T31.Certificates.Pilot.ClearedD0_1_0
public import T31.Certificates.Pilot.ClearedD1_0_0
public import T31.Certificates.Pilot.ClearedD1_1_0

/-!
The classes with the numbers 0, 1, 32 and 33. Their searches need no prices of stars (`freeStars`).
-/

@[expose] public section
noncomputable section
namespace T31.Solve.Paid
open Assembly Labels
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace C0_0_0
open T31.Solve.C0_0_0
theorem freeStars : P13 :=
  oneZero (i:=0) (d:=basis) (ks:=deadKeys) rfl rfl (by decide +kernel)

theorem free (p : Plan) (last : Last p) : Done (Shelf.complete p) 0 :=
  settled p last freeStars

end C0_0_0

namespace C0_1_0
open T31.Solve.C0_1_0
theorem freeStars : P13 :=
  oneZero (i:=32) (d:=basis) (ks:=deadKeys) rfl rfl (by decide +kernel)

theorem free (p : Plan) (last : Last p) : Done (Shelf.complete p) 32 :=
  settled p last freeStars

end C0_1_0

namespace C1_0_0
open T31.Solve.C1_0_0
theorem freeStars : P13 :=
  oneZero (i:=1) (d:=basis) (ks:=deadKeys) rfl rfl (by decide +kernel)

theorem free (p : Plan) (last : Last p) : Done (Shelf.complete p) 1 :=
  settled p last freeStars

end C1_0_0

namespace C1_1_0
open T31.Solve.C1_1_0
theorem freeStars : P13 :=
  oneZero (i:=33) (d:=basis) (ks:=deadKeys) rfl rfl (by decide +kernel)

theorem free (p : Plan) (last : Last p) : Done (Shelf.complete p) 33 :=
  settled p last freeStars

end C1_1_0
end T31.Solve.Paid
end
