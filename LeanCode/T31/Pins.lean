module
meta import T31Reader
public import T31.Restore
public import T31.Extract

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
restore "Pins.02.bin" branch31 smoothEq
abbrev31 "Pins.01.bin"
