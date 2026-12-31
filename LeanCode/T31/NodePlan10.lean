module
public import T31.NodeJoint10
@[expose] public section
namespace T31.Node
open T31.One Lane Cert
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def faceCapBool (v : Node10.Face) :=
  Nat.ble v.hm 1073741824 && Nat.ble v.d0 268435456 && Nat.ble v.d1 268435456 &&
  Nat.ble v.d2 268435456 && Nat.ble v.goal 1152921504606846976

noncomputable def planBool (d : Data) (f a b c : ℕ) (v : Node10.Face) (s t u : ℕ) (goal : ℤ) :=
  faceCapBool v && rateBool10 v (weight d f a) (weight d f b) (weight d f c) &&
    Nat.ble (Nat.shiftLeft (goal+39000000000000).toNat 56)
      ((v.goal + Nat.shiftLeft (s+t+u) 50)*100000000000)

noncomputable section

def centre10 (s : ℕ) : ℝ := (s:ℝ)/64-128
def case10 (f a b c : ℕ) (odd long : Bool) (v : Node10.Face) (x y z : Node10.Way)
    (s t u : ℕ) : Plan10 :=
  ⟨f,a,b,c,odd,long,v,x,y,z,centre10 s,centre10 t,centre10 u⟩

theorem plan10_ok {d : Data} {f a b c s t u : ℕ} {v : Node10.Face} {goal : ℤ}
    (p : planBool d f a b c v s t u goal = true) (odd long : Bool) (x y z : Node10.Way) :
    (case10 f a b c odd long v x y z s t u).Valid d (goal/scale) := by
  simp only [planBool,faceCapBool,Bool.and_eq_true,Nat.ble_eq] at p
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,e⟩,q⟩,h⟩,l⟩ := p
  refine ⟨⟨a,b,c,e,q⟩,h,?_⟩
  change ((goal+39000000000000).toNat <<< 56) ≤
    (v.goal + ((s+t+u) <<< 50))*100000000000 at l
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq] at l
  have E := Nat.cast_le (α:=ℝ) |>.mpr l
  have L := Int.cast_le (R:=ℝ) |>.mpr (Int.self_le_toNat (goal+39000000000000))
  push_cast at E L
  dsimp only [case10,centre10,fp56,scale]
  linarith only [L,E]

theorem run_root10 {p : Plan10} {d : Data} {tgt : ℤ} {s t u : Span9} {i j k : ℕ}
    {g x y z m}
    (v : p.Valid d (tgt/scale))
    (h : Checked3 (GeoSpec10 d) ⟨0,i,j,k⟩ g)
    (a : Checked1 (p.route d).X 0 i x) (b : Checked1 (p.route d).Y 0 j y)
    (c : Checked1 (p.route d).Z 0 k z)
    (r : Nat.beq (roots s t u i j k) m = true)
    (e : Node10.walk p.long p.face p.x p.y p.z g x y z m = true) :
    Root10 d (price10 d p.f p.a p.b p.c p.odd) (tgt/scale) s t u i j k := by
  apply root10
  rw [Nat.eq_of_beq_eq_true r]
  exact p.run_ok d _ v h a b c e

theorem empty_root10 {d : Data} {F : Surface} {T : ℝ} {s t u : Span9} {i j k : ℕ}
    (p : Nat.beq (roots s t u i j k) 0 = true) : Root10 d F T s t u i j k :=
  root10 (empty p)

theorem cover27 {d : Data} {f : ℕ} {tgt : ℤ} {s t u : Span9}
    (test : (fits9 s d f 0 && fits9 t d f 1 && fits9 u d f 2) = true)
    (r0 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 0 0 0)
    (r1 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 0 0 1)
    (r2 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 0 0 2)
    (r3 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 0 1 0)
    (r4 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 0 1 1)
    (r5 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 0 1 2)
    (r6 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 0 2 0)
    (r7 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 0 2 1)
    (r8 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 0 2 2)
    (r9 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 1 0 0)
    (r10 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 1 0 1)
    (r11 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 1 0 2)
    (r12 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 1 1 0)
    (r13 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 1 1 1)
    (r14 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 1 1 2)
    (r15 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 1 2 0)
    (r16 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 1 2 1)
    (r17 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 1 2 2)
    (r18 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 2 0 0)
    (r19 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 2 0 1)
    (r20 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 2 0 2)
    (r21 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 2 1 0)
    (r22 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 2 1 1)
    (r23 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 2 1 2)
    (r24 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 2 2 0)
    (r25 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 2 2 1)
    (r26 : Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u 2 2 2)
    : FaceBound d f tgt := by
  apply face10 test
  intro x y z a b c
  interval_cases x <;> interval_cases y <;> interval_cases z
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9
  · exact r10
  · exact r11
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact r16
  · exact r17
  · exact r18
  · exact r19
  · exact r20
  · exact r21
  · exact r22
  · exact r23
  · exact r24
  · exact r25
  · exact r26
end
end T31.Node
