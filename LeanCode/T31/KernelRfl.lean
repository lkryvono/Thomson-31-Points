module
meta import T31Reader
public import Lean.Elab.Tactic.Basic

@[expose] public section
-- Supply the reflexivity term directly. Definitional equality is checked
-- at declaration checking, without duplicate unfolding by the elaborator.
