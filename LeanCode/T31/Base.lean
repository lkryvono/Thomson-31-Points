module
meta import T31Reader
public import T31.Defs

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
circuit31 "Base.bin"
