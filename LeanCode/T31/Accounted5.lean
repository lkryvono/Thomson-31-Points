module
public import T31.Rents5
public import T31.Heat5
public import T31.Certificates.Pay.Pay5J0
public import T31.Certificates.Pay.Pay5J1
public import T31.Certificates.Pay.Pay5J2
public import T31.Certificates.Pay.Pay5J3
public import T31.Certificates.Pay.Pay5J4
public import T31.Certificates.Pay.Pay5J5
public import T31.Certificates.Pay.Pay5J6
public import T31.Certificates.Pay.Pay5J7
public import T31.Certificates.Pay.Pay5J8
public import T31.Certificates.Pay.Pay5J9
public import T31.Certificates.Pay.Pay5J10
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 22000
open G16 G16.Zone
namespace ProofGrid5
public theorem paidOK : Scope (billTest till (Roll.mk Pages5.master 15889 stamp) Due5.master) 0 1024 := (combine 480 (combine 192 (combine 96 valid0 valid96) (combine 288 valid192 (combine 384 valid288 valid384))) (combine 768 (combine 576 valid480 (combine 672 valid576 valid672)) (combine 864 valid768 (combine 960 valid864 valid960))))
end ProofGrid5
