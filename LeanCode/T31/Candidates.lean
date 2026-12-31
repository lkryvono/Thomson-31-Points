module
meta import T31Reader
public import T31.Build
public import T31.Output
public import T31.Layout

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
namespace T31.Search.Packed
noncomputable section

theorem optionsRaw (t : Tables31) (s : State31) (w b x l c : Nat) (p : Move31) :
    options31 t s (args w b x l c) p = (form t s (args w b x l c) p).options t := by
  unfold form
  rewrite [optRestore,endRestore]
  rewrite [←simOptions]
  refine Eq.trans ?_ (varOpts t s w b x l c p (endPlain t s (args w b x l c) p) 4294967295)
  kernel_rfl
end
end T31.Search.Packed
