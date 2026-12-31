module
public import T31.Certificates.Band.Band4J0
public import T31.Certificates.Band.Band4J1
public import T31.Certificates.Band.Band4J2
public import T31.Certificates.Band.Band4J3
public import T31.Certificates.Band.Band4J4
public import T31.Certificates.Band.Band4J5
public import T31.Certificates.Band.Band4J6
public import T31.Certificates.Band.Band4J7
public import T31.Certificates.Band.Band4J8
public import T31.Certificates.Band.Band4J9
public import T31.Certificates.Band.Band4J10
public import T31.Certificates.Band.Band4J11
public import T31.Certificates.Band.Band4J12
public import T31.Certificates.Band.Band4J13
public import T31.Certificates.Band.Band4J14
public import T31.Certificates.Band.Band4J15
public import T31.Certificates.Band.Band4J16
public import T31.Certificates.Band.Band4J17
public import T31.Certificates.Band.Band4J18
public import T31.Certificates.Band.Band4J19
public import T31.Certificates.Band.Band4J20
public import T31.Certificates.Band.Band4J21
public import T31.Certificates.Band.Band4J22
public import T31.Certificates.Band.Band4J23
public import T31.Certificates.Band.Band4J24
public import T31.Certificates.Band.Band4J25
public import T31.Certificates.Band.Band4J26
public import T31.Certificates.Band.Band4J27
public import T31.Certificates.Band.Band4J28
public import T31.Certificates.Band.Band4J29
public import T31.Certificates.Band.Band4J30
public import T31.Certificates.Band.Band4J31
public import T31.Certificates.Band.Band4J32
public import T31.Certificates.Band.Band4J33
public import T31.Certificates.Band.Band4J34
public import T31.Certificates.Band.Band4J35
public import T31.Certificates.Band.Band4J36
public import T31.Certificates.Band.Band4J37
public import T31.Certificates.Band.Band4J38
public import T31.Certificates.Band.Band4J39
public import T31.Certificates.Band.Band4J40
public import T31.Certificates.Band.Band4J41
public import T31.Certificates.Band.Band4J42
public import T31.RadialBank
public import T31.PXH4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open T31 T31.Rims T31.Axes T31.Words Speed Harmonic4
namespace Spokes4
noncomputable section
noncomputable def rad : Outer.Radius := ⟨2240000000,by decide⟩
noncomputable def registers : Files := (((((Band4J0.registers ++ Band4J1.registers) ++ (Band4J2.registers ++ (Band4J3.registers ++ Band4J4.registers))) ++ ((Band4J5.registers ++ Band4J6.registers) ++ (Band4J7.registers ++ (Band4J8.registers ++ Band4J9.registers)))) ++ (((Band4J10.registers ++ Band4J11.registers) ++ (Band4J12.registers ++ (Band4J13.registers ++ Band4J14.registers))) ++ ((Band4J15.registers ++ (Band4J16.registers ++ Band4J17.registers)) ++ (Band4J18.registers ++ (Band4J19.registers ++ Band4J20.registers))))) ++ ((((Band4J21.registers ++ Band4J22.registers) ++ (Band4J23.registers ++ (Band4J24.registers ++ Band4J25.registers))) ++ ((Band4J26.registers ++ (Band4J27.registers ++ Band4J28.registers)) ++ (Band4J29.registers ++ (Band4J30.registers ++ Band4J31.registers)))) ++ (((Band4J32.registers ++ Band4J33.registers) ++ (Band4J34.registers ++ (Band4J35.registers ++ Band4J36.registers))) ++ ((Band4J37.registers ++ (Band4J38.registers ++ Band4J39.registers)) ++ (Band4J40.registers ++ (Band4J41.registers ++ Band4J42.registers))))))
theorem accepted : Files.Good registers tab rad := (Files.add (Files.add (Files.add (Files.add (Files.add Band4J0.accepted Band4J1.accepted) (Files.add Band4J2.accepted (Files.add Band4J3.accepted Band4J4.accepted))) (Files.add (Files.add Band4J5.accepted Band4J6.accepted) (Files.add Band4J7.accepted (Files.add Band4J8.accepted Band4J9.accepted)))) (Files.add (Files.add (Files.add Band4J10.accepted Band4J11.accepted) (Files.add Band4J12.accepted (Files.add Band4J13.accepted Band4J14.accepted))) (Files.add (Files.add Band4J15.accepted (Files.add Band4J16.accepted Band4J17.accepted)) (Files.add Band4J18.accepted (Files.add Band4J19.accepted Band4J20.accepted))))) (Files.add (Files.add (Files.add (Files.add Band4J21.accepted Band4J22.accepted) (Files.add Band4J23.accepted (Files.add Band4J24.accepted Band4J25.accepted))) (Files.add (Files.add Band4J26.accepted (Files.add Band4J27.accepted Band4J28.accepted)) (Files.add Band4J29.accepted (Files.add Band4J30.accepted Band4J31.accepted)))) (Files.add (Files.add (Files.add Band4J32.accepted Band4J33.accepted) (Files.add Band4J34.accepted (Files.add Band4J35.accepted Band4J36.accepted))) (Files.add (Files.add Band4J37.accepted (Files.add Band4J38.accepted Band4J39.accepted)) (Files.add Band4J40.accepted (Files.add Band4J41.accepted Band4J42.accepted))))))

end
end Spokes4

-- The local theorem audit includes private lemmas.
