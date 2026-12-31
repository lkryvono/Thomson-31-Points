module
public import T31.Charges13
public import T31.Chord13
public import T31.PaneLink
@[expose] public section
noncomputable section
namespace G16.Production
/-- Bundle the resolved public constants, with no fields for private buffers. -/
structure Issue where
  s : Pane.Sheet
  b : Pane.Book
  g : Box.Store
  a : Toll.Ledger
  size : Nat
  frames : Nat
  bins : Nat
structure Issued (d : Issue) : Prop where
  tiles : Box.Good d.s.grid d.g 0 d.size
  pages : Chord.Done d.s d.b 0 d.frames
  matchRows : Pane.Matched d.g d.s.grid.n d.size d.b 0 d.frames
  payments : Toll.Balanced d.a 0 d.bins
end G16.Production
end
