module
public import T31.SpotRows

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Cert
variable {t : Tables} {g : QBGrid} {l n : ℕ}

def shard (t : Tables) (g : QBGrid) (l n : ℕ) :=
  every (fun j => bindN (Nat.add l j) (checkSpot t g)) n
def Taken (t : Tables) (g : QBGrid) (n : ℕ) :=
  ∀ r, r<n → checkSpot t g r = true
theorem Taken.start (a : every (checkSpot t g) n = true) : Taken t g n :=
  forall_ok a
theorem Taken.more (a : Taken t g l) (b : shard t g l n = true) :
    Taken t g (l+n) := by
  intro r hr
  by_cases u : r<l
  · exact a r u
  have v := unbind (forall_ok b (r-l) (by omega))
  rwa [show Nat.add l (r-l) = r from Nat.add_sub_of_le (by omega)] at v

theorem Taken.spots (a : Taken t g g.g.n) : SpotGeo t g := good_spots a

end
end T31.One.Lane.Fix
