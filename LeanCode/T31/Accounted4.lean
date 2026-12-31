module
public import T31.Rents4
public import T31.Heat4
public import T31.Certificates.Pay.Pay4J0
public import T31.Certificates.Pay.Pay4J1
public import T31.Certificates.Pay.Pay4J2
public import T31.Certificates.Pay.Pay4J3
public import T31.Certificates.Pay.Pay4J4
public import T31.Certificates.Pay.Pay4J5
public import T31.Certificates.Pay.Pay4J6
public import T31.Certificates.Pay.Pay4J7
public import T31.Certificates.Pay.Pay4J8
public import T31.Certificates.Pay.Pay4J9
public import T31.Certificates.Pay.Pay4J10
public import T31.Certificates.Pay.Pay4J11
public import T31.Certificates.Pay.Pay4J12
public import T31.Certificates.Pay.Pay4J13
public import T31.Certificates.Pay.Pay4J14
public import T31.Certificates.Pay.Pay4J15
public import T31.Certificates.Pay.Pay4J16
public import T31.Certificates.Pay.Pay4J17
public import T31.Certificates.Pay.Pay4J18
public import T31.Certificates.Pay.Pay4J19
public import T31.Certificates.Pay.Pay4J20
public import T31.Certificates.Pay.Pay4J21
public import T31.Certificates.Pay.Pay4J22
public import T31.Certificates.Pay.Pay4J23
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 22000
open G16 G16.Zone
namespace ProofGrid4
public theorem paidOK : Scope (billTest till (Roll.mk Pages4.master 20552 stamp) Due4.master) 0 2304 := (combine 1152 (combine 576 (combine 288 (combine 96 valid0 (combine 192 valid96 valid192)) (combine 384 valid288 (combine 480 valid384 valid480))) (combine 864 (combine 672 valid576 (combine 768 valid672 valid768)) (combine 960 valid864 (combine 1056 valid960 valid1056)))) (combine 1728 (combine 1440 (combine 1248 valid1152 (combine 1344 valid1248 valid1344)) (combine 1536 valid1440 (combine 1632 valid1536 valid1632))) (combine 2016 (combine 1824 valid1728 (combine 1920 valid1824 valid1920)) (combine 2112 valid2016 (combine 2208 valid2112 valid2208)))))
end ProofGrid4
