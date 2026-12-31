module
import all T31.Certificates.Ball.RData
import all T31.Certificates.R5.W6
public import T31.R5.W6Pairs0
public import T31.R5.W6Pairs3
public import T31.R5.W6Pairs6
public import T31.R5.W6Pairs9
public import T31.R5.W6Pairs12
public import T31.R5.W6Pairs15
public import T31.R5.W6Pairs18
public import T31.R5.W6Pairs21
public import T31.R5.W6Pairs24
public import T31.R5.W6Pairs27
public import T31.R5.W6Link
public import T31.R5.W6PSD
public import T31.R5.Finish

@[expose] public section

namespace T31.Ball.Cert.W6
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem mixed (i j : Fin 31) (h : i < j) : mixOk D i j = true := by
  apply mixed_row _ h
  fin_cases i
  · exact m0
  · exact m1
  · exact m2
  · exact m3
  · exact m4
  · exact m5
  · exact m6
  · exact m7
  · exact m8
  · exact m9
  · exact m10
  · exact m11
  · exact m12
  · exact m13
  · exact m14
  · exact m15
  · exact m16
  · exact m17
  · exact m18
  · exact m19
  · exact m20
  · exact m21
  · exact m22
  · exact m23
  · exact m24
  · exact m25
  · exact m26
  · exact m27
  · exact m28
  · exact m29
  · exact m30

theorem point (i : Fin 31) : oneOk D i = true := by
  fin_cases i
  · exact o0
  · exact o1
  · exact o2
  · exact o3
  · exact o4
  · exact o5
  · exact o6
  · exact o7
  · exact o8
  · exact o9
  · exact o10
  · exact o11
  · exact o12
  · exact o13
  · exact o14
  · exact o15
  · exact o16
  · exact o17
  · exact o18
  · exact o19
  · exact o20
  · exact o21
  · exact o22
  · exact o23
  · exact o24
  · exact o25
  · exact o26
  · exact o27
  · exact o28
  · exact o29
  · exact o30

theorem inputs : Inputs T D Audit.spec2 params cols := by
  refine ⟨?_,rfl,rfl,mixed,point,psd,charts,bind_checked,?_,?_,?_,?_,?_,?_⟩
  · constructor <;> decide +kernel
  · decide +kernel
  · norm_num [Table.radius,T]
  · norm_num [Table.radius,T,D]
  · decide +kernel
  · norm_num [Audit.spec2]
  · norm_num [Audit.spec2,Table.radius,T]

theorem certified : Family Audit.spec2 := family inputs

theorem exterior31 {d : Thomson31.Parameters} (hd : Thomson31.IsReference d)
    {Y : Config 31} (hy : Thomson31.IsConfiguration Y) (sy : Thomson31.Stationary Y)
    (le : Thomson31.E Y ≤ Thomson31.E (Thomson31.X d))
    (hw : ∀ i j, i < j → Audit.spec2.W.lo i j/(10:ℝ)^11 ≤ chord Y i j ∧
       chord Y i j ≤ Audit.spec2.W.hi i j/(10:ℝ)^11)
    (neq : ¬ Thomson31.Congruent Y (Thomson31.X d)) :
    Audit.spec2.v/(10:ℝ)^11 < gram (Thomson31.X d) Y :=
  exterior certified hd hy sy le hw neq
end T31.Ball.Cert.W6
