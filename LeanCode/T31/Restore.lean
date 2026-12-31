module
meta import T31Reader
public import T31.Search

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem node31 (f : Nat → Nat → Nat) (x y u v : Nat) (a : x=u) (b : y=v) :
    f x y = f u v := by rw [a,b]

theorem swapG0 (x y u v : Nat) (a : x=u) (b : y=v) :
    Nat.land y x = Nat.land u v := by rw [a,b]; exact Nat.and_comm _ _

theorem swapG1 (x y u v : Nat) (a : x=u) (b : y=v) :
    Nat.lor y x = Nat.lor u v := by rw [a,b]; exact Nat.or_comm _ _

theorem swapG2 (x y u v : Nat) (a : x=u) (b : y=v) :
    Nat.xor y x = Nat.xor u v := by rw [a,b]; exact Nat.xor_comm _ _

theorem swapG3 (x y u v : Nat) (a : x=u) (b : y=v) :
    Nat.add y x = Nat.add u v := by rw [a,b]; exact Nat.add_comm _ _

theorem swapG5 (x y u v : Nat) (a : x=u) (b : y=v) :
    Nat.mul y x = Nat.mul u v := by rw [a,b]; exact Nat.mul_comm _ _
theorem appState31
    (x0 y0 : Nat) (e0 : x0=y0)
    (x1 y1 : Nat) (e1 : x1=y1)
    (x2 y2 : Nat) (e2 : x2=y2)
    (x3 y3 : Nat) (e3 : x3=y3)
    (x4 y4 : Nat) (e4 : x4=y4)
    (x5 y5 : Nat) (e5 : x5=y5)
    (x6 y6 : Nat) (e6 : x6=y6)
    (x7 y7 : Nat) (e7 : x7=y7)
    (x8 y8 : Nat) (e8 : x8=y8)
    (x9 y9 : Nat) (e9 : x9=y9)
    (x10 y10 : Nat) (e10 : x10=y10)
    (x11 y11 : Nat) (e11 : x11=y11)
    (x12 y12 : Nat) (e12 : x12=y12)
    (x13 y13 : Nat) (e13 : x13=y13)
    (x14 y14 : Nat) (e14 : x14=y14)
    (x15 y15 : Nat) (e15 : x15=y15)
    (x16 y16 : Nat) (e16 : x16=y16)
    (x17 y17 : Nat) (e17 : x17=y17)
    (x18 y18 : Nat) (e18 : x18=y18)
    (x19 y19 : Nat) (e19 : x19=y19)
    (x20 y20 : Nat) (e20 : x20=y20)
    (x21 y21 : Nat) (e21 : x21=y21)
    (x22 y22 : Nat) (e22 : x22=y22)
    (x23 y23 : Nat) (e23 : x23=y23)
    (x24 y24 : Nat) (e24 : x24=y24)
    (x25 y25 : Nat) (e25 : x25=y25)
    (x26 y26 : Nat) (e26 : x26=y26)
    (x27 y27 : Nat) (e27 : x27=y27)
    (x28 y28 : Nat) (e28 : x28=y28)
    (x29 y29 : Nat) (e29 : x29=y29)
    (x30 y30 : Nat) (e30 : x30=y30)
    (x31 y31 : Nat) (e31 : x31=y31)
    (x32 y32 : Nat) (e32 : x32=y32)
    (x33 y33 : Nat) (e33 : x33=y33)
    (x34 y34 : Nat) (e34 : x34=y34)
    (x35 y35 : Nat) (e35 : x35=y35)
    (x36 y36 : Nat) (e36 : x36=y36)
    (x37 y37 : Nat) (e37 : x37=y37)
    (x38 y38 : Nat) (e38 : x38=y38)
    (x39 y39 : Nat) (e39 : x39=y39)
    (x40 y40 : Nat) (e40 : x40=y40)
    (x41 y41 : Nat) (e41 : x41=y41)
    (x42 y42 : Nat) (e42 : x42=y42)
    (x43 y43 : Nat) (e43 : x43=y43)
    (x44 y44 : Nat) (e44 : x44=y44)
    : State31.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 = State31.mk y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 := by
  subst_vars
  rfl
theorem appBill31
    (x0 y0 : Nat) (e0 : x0=y0)
    (x1 y1 : Nat) (e1 : x1=y1)
    : Bill31.mk x0 x1 = Bill31.mk y0 y1 := by
  subst_vars
  rfl
