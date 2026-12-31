module
meta import T31Reader
public import T31.Restore

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
restore "Plain.01.bin" branch31 plainEq
restore "Plain.02.bin" bill31 plainBillEq
