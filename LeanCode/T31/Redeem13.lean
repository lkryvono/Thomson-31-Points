module
public import T31.Issued13
public import T31.ChordSound
public import T31.PaySheet

@[expose] public section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open T31 T31.Words T31.CaseGeometry T31.Face T31.Slip T31.Assembly T31.Rims T31.Census T31.Redis
namespace G16.Production
noncomputable section
open Orbit
def Issue.stock (d : Issue) : Stock := ⟨d.s,d.b,d.g,d.a,d.size,d.frames,d.bins⟩
theorem sound {d : Issue} (h : Issued d) : Sound d.stock :=
  ⟨h.tiles,T31.ChordSound.done h.pages,h.matchRows,h.payments⟩
theorem authorized {d : Issue} (h : Issued d) : ∃ w, Accepted d.stock w :=
  available (sound h)

structure Certified (s : Sheet) (b : Radials) (d : Issue) (pool : Pool) (x : Group) : Prop where
  terms : s.Verified
  prices : Issued d
  lines : Paid b
  paths : pool.Tied x 0 pool.size
  matchesWord : Links pool s.words

theorem Certified.limit {Y : Config} {A : Faceted Y} {p : T31.Label → ℕ}
    {s : Sheet} {pool : Pool} {x : Group} {b : Radials} {d : Issue}
    (h : Certified s b d pool x)
    (g : Ready31 A) (hy : minimizes Y) (hi : ∀ i, deg A i ≤ 8)
    (lo : (eight A).card ≤ 1) (k : s.key=index A)
    (t : Reads b d.stock pool x s A p) : (∑ i, (p i:ℤ)) ≤ s.net :=
  Production.limit g hy hi lo k h.terms (sound h.prices) h.lines h.paths h.matchesWord t
end
end G16.Production

-- The local theorem audit includes private lemmas.
