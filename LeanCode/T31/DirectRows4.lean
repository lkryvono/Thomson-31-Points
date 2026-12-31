module
public import T31.RackCheck
public import T31.Certificates.Cart.Cart4
public import T31.Certificates.MarketMap.MarketMap4
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 22000
open G16 G16.Zone
namespace ProofGrid4
open G16.Bridge.Markets
private theorem p0 : Scope (checkTarget trays retrieve row4 common4) 0 256 := tested (n:=256) 256 rfl (by decide +kernel)
private theorem p256 : Scope (checkTarget trays retrieve row4 common4) 256 512 := tested (n:=256) 512 rfl (by decide +kernel)
private theorem p512 : Scope (checkTarget trays retrieve row4 common4) 512 768 := tested (n:=256) 768 rfl (by decide +kernel)
private theorem p768 : Scope (checkTarget trays retrieve row4 common4) 768 1024 := tested (n:=256) 1024 rfl (by decide +kernel)
private theorem p1024 : Scope (checkTarget trays retrieve row4 common4) 1024 1280 := tested (n:=256) 1280 rfl (by decide +kernel)
private theorem p1280 : Scope (checkTarget trays retrieve row4 common4) 1280 1536 := tested (n:=256) 1536 rfl (by decide +kernel)
private theorem p1536 : Scope (checkTarget trays retrieve row4 common4) 1536 1792 := tested (n:=256) 1792 rfl (by decide +kernel)
private theorem p1792 : Scope (checkTarget trays retrieve row4 common4) 1792 2048 := tested (n:=256) 2048 rfl (by decide +kernel)
private theorem p2048 : Scope (checkTarget trays retrieve row4 common4) 2048 2304 := tested (n:=256) 2304 rfl (by decide +kernel)
private theorem p2304 : Scope (checkTarget trays retrieve row4 common4) 2304 2560 := tested (n:=256) 2560 rfl (by decide +kernel)
private theorem p2560 : Scope (checkTarget trays retrieve row4 common4) 2560 2816 := tested (n:=256) 2816 rfl (by decide +kernel)
private theorem p2816 : Scope (checkTarget trays retrieve row4 common4) 2816 3072 := tested (n:=256) 3072 rfl (by decide +kernel)
private theorem p3072 : Scope (checkTarget trays retrieve row4 common4) 3072 3328 := tested (n:=256) 3328 rfl (by decide +kernel)
private theorem p3328 : Scope (checkTarget trays retrieve row4 common4) 3328 3584 := tested (n:=256) 3584 rfl (by decide +kernel)
private theorem p3584 : Scope (checkTarget trays retrieve row4 common4) 3584 3840 := tested (n:=256) 3840 rfl (by decide +kernel)
private theorem p3840 : Scope (checkTarget trays retrieve row4 common4) 3840 4096 := tested (n:=256) 4096 rfl (by decide +kernel)
private theorem p4096 : Scope (checkTarget trays retrieve row4 common4) 4096 4352 := tested (n:=256) 4352 rfl (by decide +kernel)
private theorem p4352 : Scope (checkTarget trays retrieve row4 common4) 4352 4608 := tested (n:=256) 4608 rfl (by decide +kernel)
private theorem p4608 : Scope (checkTarget trays retrieve row4 common4) 4608 4864 := tested (n:=256) 4864 rfl (by decide +kernel)
private theorem p4864 : Scope (checkTarget trays retrieve row4 common4) 4864 5120 := tested (n:=256) 5120 rfl (by decide +kernel)
private theorem p5120 : Scope (checkTarget trays retrieve row4 common4) 5120 5376 := tested (n:=256) 5376 rfl (by decide +kernel)
private theorem p5376 : Scope (checkTarget trays retrieve row4 common4) 5376 5632 := tested (n:=256) 5632 rfl (by decide +kernel)
private theorem p5632 : Scope (checkTarget trays retrieve row4 common4) 5632 5888 := tested (n:=256) 5888 rfl (by decide +kernel)
private theorem p5888 : Scope (checkTarget trays retrieve row4 common4) 5888 6144 := tested (n:=256) 6144 rfl (by decide +kernel)
private theorem p6144 : Scope (checkTarget trays retrieve row4 common4) 6144 6400 := tested (n:=256) 6400 rfl (by decide +kernel)
private theorem p6400 : Scope (checkTarget trays retrieve row4 common4) 6400 6656 := tested (n:=256) 6656 rfl (by decide +kernel)
private theorem p6656 : Scope (checkTarget trays retrieve row4 common4) 6656 6912 := tested (n:=256) 6912 rfl (by decide +kernel)
private theorem p6912 : Scope (checkTarget trays retrieve row4 common4) 6912 7168 := tested (n:=256) 7168 rfl (by decide +kernel)
private theorem p7168 : Scope (checkTarget trays retrieve row4 common4) 7168 7424 := tested (n:=256) 7424 rfl (by decide +kernel)
private theorem p7424 : Scope (checkTarget trays retrieve row4 common4) 7424 7680 := tested (n:=256) 7680 rfl (by decide +kernel)
private theorem p7680 : Scope (checkTarget trays retrieve row4 common4) 7680 7936 := tested (n:=256) 7936 rfl (by decide +kernel)
private theorem p7936 : Scope (checkTarget trays retrieve row4 common4) 7936 8192 := tested (n:=256) 8192 rfl (by decide +kernel)
private theorem p8192 : Scope (checkTarget trays retrieve row4 common4) 8192 8448 := tested (n:=256) 8448 rfl (by decide +kernel)
private theorem p8448 : Scope (checkTarget trays retrieve row4 common4) 8448 8704 := tested (n:=256) 8704 rfl (by decide +kernel)
private theorem p8704 : Scope (checkTarget trays retrieve row4 common4) 8704 8960 := tested (n:=256) 8960 rfl (by decide +kernel)
private theorem p8960 : Scope (checkTarget trays retrieve row4 common4) 8960 9216 := tested (n:=256) 9216 rfl (by decide +kernel)
private theorem p9216 : Scope (checkTarget trays retrieve row4 common4) 9216 9472 := tested (n:=256) 9472 rfl (by decide +kernel)
private theorem p9472 : Scope (checkTarget trays retrieve row4 common4) 9472 9728 := tested (n:=256) 9728 rfl (by decide +kernel)
private theorem p9728 : Scope (checkTarget trays retrieve row4 common4) 9728 9984 := tested (n:=256) 9984 rfl (by decide +kernel)
private theorem p9984 : Scope (checkTarget trays retrieve row4 common4) 9984 10240 := tested (n:=256) 10240 rfl (by decide +kernel)
private theorem p10240 : Scope (checkTarget trays retrieve row4 common4) 10240 10304 := tested (n:=64) 10304 rfl (by decide +kernel)
private theorem targets : Scope (checkTarget trays retrieve row4 common4) 0 10304 := (combine 5120 (combine 2560 (combine 1280 (combine 512 (combine 256 p0 p256) (combine 768 p512 (combine 1024 p768 p1024))) (combine 1792 (combine 1536 p1280 p1536) (combine 2048 p1792 (combine 2304 p2048 p2304)))) (combine 3840 (combine 3072 (combine 2816 p2560 p2816) (combine 3328 p3072 (combine 3584 p3328 p3584))) (combine 4352 (combine 4096 p3840 p4096) (combine 4608 p4352 (combine 4864 p4608 p4864))))) (combine 7680 (combine 6400 (combine 5632 (combine 5376 p5120 p5376) (combine 5888 p5632 (combine 6144 p5888 p6144))) (combine 6912 (combine 6656 p6400 p6656) (combine 7168 p6912 (combine 7424 p7168 p7424)))) (combine 8960 (combine 8192 (combine 7936 p7680 p7936) (combine 8448 p8192 (combine 8704 p8448 p8704))) (combine 9728 (combine 9216 p8960 (combine 9472 p9216 p9472)) (combine 9984 p9728 (combine 10240 p9984 p10240))))))
public theorem seekOK : Ask seek4 four trays.flat := asked targets seek4
end ProofGrid4
