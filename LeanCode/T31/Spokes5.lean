module
public import T31.Certificates.Band.Band5J0
public import T31.Certificates.Band.Band5J1
public import T31.Certificates.Band.Band5J2
public import T31.Certificates.Band.Band5J3
public import T31.Certificates.Band.Band5J4
public import T31.Certificates.Band.Band5J5
public import T31.Certificates.Band.Band5J6
public import T31.Certificates.Band.Band5J7
public import T31.Certificates.Band.Band5J8
public import T31.Certificates.Band.Band5J9
public import T31.Certificates.Band.Band5J10
public import T31.Certificates.Band.Band5J11
public import T31.Certificates.Band.Band5J12
public import T31.Certificates.Band.Band5J13
public import T31.Certificates.Band.Band5J14
public import T31.Certificates.Band.Band5J15
public import T31.Certificates.Band.Band5J16
public import T31.Certificates.Band.Band5J17
public import T31.Certificates.Band.Band5J18
public import T31.Certificates.Band.Band5J19
public import T31.Certificates.Band.Band5J20
public import T31.Certificates.Band.Band5J21
public import T31.Certificates.Band.Band5J22
public import T31.Certificates.Band.Band5J23
public import T31.Certificates.Band.Band5J24
public import T31.Certificates.Band.Band5J25
public import T31.Certificates.Band.Band5J26
public import T31.Certificates.Band.Band5J27
public import T31.Certificates.Band.Band5J28
public import T31.Certificates.Band.Band5J29
public import T31.Certificates.Band.Band5J30
public import T31.Certificates.Band.Band5J31
public import T31.Certificates.Band.Band5J32
public import T31.Certificates.Band.Band5J33
public import T31.Certificates.Band.Band5J34
public import T31.Certificates.Band.Band5J35
public import T31.Certificates.Band.Band5J36
public import T31.Certificates.Band.Band5J37
public import T31.RadialBank
public import T31.Harmonic5

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open T31 T31.Rims T31.Axes T31.Words Speed Harmonic5
namespace Spokes5
noncomputable section
noncomputable def rad : Outer.Radius := ⟨2240000000,by decide⟩
noncomputable def registers : Files := (((((Band5J0.registers ++ Band5J1.registers) ++ (Band5J2.registers ++ Band5J3.registers)) ++ ((Band5J4.registers ++ Band5J5.registers) ++ (Band5J6.registers ++ (Band5J7.registers ++ Band5J8.registers)))) ++ (((Band5J9.registers ++ Band5J10.registers) ++ (Band5J11.registers ++ (Band5J12.registers ++ Band5J13.registers))) ++ ((Band5J14.registers ++ Band5J15.registers) ++ (Band5J16.registers ++ (Band5J17.registers ++ Band5J18.registers))))) ++ ((((Band5J19.registers ++ Band5J20.registers) ++ (Band5J21.registers ++ Band5J22.registers)) ++ ((Band5J23.registers ++ Band5J24.registers) ++ (Band5J25.registers ++ (Band5J26.registers ++ Band5J27.registers)))) ++ (((Band5J28.registers ++ Band5J29.registers) ++ (Band5J30.registers ++ (Band5J31.registers ++ Band5J32.registers))) ++ ((Band5J33.registers ++ Band5J34.registers) ++ (Band5J35.registers ++ (Band5J36.registers ++ Band5J37.registers))))))
theorem accepted : Files.Good registers tab rad := (Files.add (Files.add (Files.add (Files.add (Files.add Band5J0.accepted Band5J1.accepted) (Files.add Band5J2.accepted Band5J3.accepted)) (Files.add (Files.add Band5J4.accepted Band5J5.accepted) (Files.add Band5J6.accepted (Files.add Band5J7.accepted Band5J8.accepted)))) (Files.add (Files.add (Files.add Band5J9.accepted Band5J10.accepted) (Files.add Band5J11.accepted (Files.add Band5J12.accepted Band5J13.accepted))) (Files.add (Files.add Band5J14.accepted Band5J15.accepted) (Files.add Band5J16.accepted (Files.add Band5J17.accepted Band5J18.accepted))))) (Files.add (Files.add (Files.add (Files.add Band5J19.accepted Band5J20.accepted) (Files.add Band5J21.accepted Band5J22.accepted)) (Files.add (Files.add Band5J23.accepted Band5J24.accepted) (Files.add Band5J25.accepted (Files.add Band5J26.accepted Band5J27.accepted)))) (Files.add (Files.add (Files.add Band5J28.accepted Band5J29.accepted) (Files.add Band5J30.accepted (Files.add Band5J31.accepted Band5J32.accepted))) (Files.add (Files.add Band5J33.accepted Band5J34.accepted) (Files.add Band5J35.accepted (Files.add Band5J36.accepted Band5J37.accepted))))))

end
end Spokes5

-- The local theorem audit includes private lemmas.
