module
meta import T31Reader
public import T31.RestoreNat
public import T31.Pins
public import T31.Signals

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
resumeNat "Keys.01.bin" leftEnd31 endRestore
resumeNat "Keys.02.bin" options31 optRestore
