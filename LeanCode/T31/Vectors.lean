module
public import T31.Stamp
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
open Card Orbit
def row4 {d : Scheme} (s0 s1 s2 s3 : Stamp d) : Track d := (Card.branch 2 (Card.branch 1 (atom s0) (atom s1)) (Card.branch 3 (atom s2) (atom s3)))
def row5 {d : Scheme} (s0 s1 s2 s3 s4 : Stamp d) : Track d := (Card.branch 2 (Card.branch 1 (atom s0) (atom s1)) (Card.branch 3 (atom s2) (Card.branch 4 (atom s3) (atom s4))))
def row6 {d : Scheme} (s0 s1 s2 s3 s4 s5 : Stamp d) : Track d := (Card.branch 3 (Card.branch 1 (atom s0) (Card.branch 2 (atom s1) (atom s2))) (Card.branch 4 (atom s3) (Card.branch 5 (atom s4) (atom s5))))
def row7 {d : Scheme} (s0 s1 s2 s3 s4 s5 s6 : Stamp d) : Track d := (Card.branch 3 (Card.branch 1 (atom s0) (Card.branch 2 (atom s1) (atom s2))) (Card.branch 5 (Card.branch 4 (atom s3) (atom s4)) (Card.branch 6 (atom s5) (atom s6))))
def row8 {d : Scheme} (s0 s1 s2 s3 s4 s5 s6 s7 : Stamp d) : Track d := (Card.branch 4 (Card.branch 2 (Card.branch 1 (atom s0) (atom s1)) (Card.branch 3 (atom s2) (atom s3))) (Card.branch 6 (Card.branch 5 (atom s4) (atom s5)) (Card.branch 7 (atom s6) (atom s7))))
def tree13 {d : Scheme} (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 : Track d) : Program d := (node 6 (node 3 (node 1 (arm u0) (node 2 (arm u1) (arm u2))) (node 4 (arm u3) (node 5 (arm u4) (arm u5)))) (node 9 (node 7 (arm u6) (node 8 (arm u7) (arm u8))) (node 11 (node 10 (arm u9) (arm u10)) (node 12 (arm u11) (arm u12)))))
def tree17 {d : Scheme} (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 : Track d) : Program d := (node 8 (node 4 (node 2 (node 1 (arm u0) (arm u1)) (node 3 (arm u2) (arm u3))) (node 6 (node 5 (arm u4) (arm u5)) (node 7 (arm u6) (arm u7)))) (node 12 (node 10 (node 9 (arm u8) (arm u9)) (node 11 (arm u10) (arm u11))) (node 14 (node 13 (arm u12) (arm u13)) (node 15 (arm u14) (node 16 (arm u15) (arm u16))))))

end G16.Bridge
end
