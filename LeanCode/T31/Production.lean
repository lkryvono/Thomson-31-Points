module
public import T31.Certificates.Bank.Bank0
public import T31.Certificates.Bank.Bank16
public import T31.Certificates.Bank.Bank32
public import T31.Certificates.Bank.Bank48
public import T31.Certificates.Bank.Bank64
public import T31.Certificates.Bank.Bank80
public import T31.Certificates.Bank.Bank96
public import T31.Certificates.Bank.Bank112
public import T31.Certificates.Bank.Bank128
public import T31.Certificates.Bank.Bank144
public import T31.Certificates.Bank.Bank160
public import T31.Certificates.Bank.Bank176
public import T31.Certificates.Bank.Bank192
public import T31.Certificates.Bank.Bank208
public import T31.Certificates.Bank.Bank224
public import T31.Certificates.Bank.Bank240
public import T31.Certificates.Bank.Bank256
public import T31.Certificates.Bank.Bank272
public import T31.Certificates.Bank.Bank288
public import T31.Certificates.Bank.Bank304
public import T31.Certificates.Bank.Bank320
public import T31.Certificates.Bank.Bank336
public import T31.Certificates.Bank.Bank352
public import T31.Certificates.Bank.Bank368
public import T31.Certificates.Bank.Bank384
public import T31.Certificates.Bank.Bank400
public import T31.Certificates.Bank.Bank416
public import T31.Certificates.Bank.Bank432
public import T31.Certificates.Bank.Bank448
set_option maxHeartbeats 0
namespace T31.Labels.Shelf
@[expose] public noncomputable def ProductionBook : Book := (combine 224 (combine 112 (combine 48 (combine 16 Bank0Book (combine 32 Bank16Book Bank32Book)) (combine 80 (combine 64 Bank48Book Bank64Book) (combine 96 Bank80Book Bank96Book))) (combine 160 (combine 128 Bank112Book (combine 144 Bank128Book Bank144Book)) (combine 192 (combine 176 Bank160Book Bank176Book) (combine 208 Bank192Book Bank208Book)))) (combine 336 (combine 272 (combine 240 Bank224Book (combine 256 Bank240Book Bank256Book)) (combine 304 (combine 288 Bank272Book Bank288Book) (combine 320 Bank304Book Bank320Book))) (combine 400 (combine 368 (combine 352 Bank336Book Bank352Book) (combine 384 Bank368Book Bank384Book)) (combine 432 (combine 416 Bank400Book Bank416Book) (combine 448 Bank432Book Bank448Book)))))
public theorem ProductionGood : Sound ProductionBook := (node 224 (node 112 (node 48 (node 16 Bank0Good (node 32 Bank16Good Bank32Good)) (node 80 (node 64 Bank48Good Bank64Good) (node 96 Bank80Good Bank96Good))) (node 160 (node 128 Bank112Good (node 144 Bank128Good Bank144Good)) (node 192 (node 176 Bank160Good Bank176Good) (node 208 Bank192Good Bank208Good)))) (node 336 (node 272 (node 240 Bank224Good (node 256 Bank240Good Bank256Good)) (node 304 (node 288 Bank272Good Bank288Good) (node 320 Bank304Good Bank320Good))) (node 400 (node 368 (node 352 Bank336Good Bank352Good) (node 384 Bank368Good Bank384Good)) (node 432 (node 416 Bank400Good Bank416Good) (node 448 Bank432Good Bank448Good)))))
end T31.Labels.Shelf
