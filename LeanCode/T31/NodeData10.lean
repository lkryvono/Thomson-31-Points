module
public import T31.NodeReal10
@[expose] public section
namespace T31.Node.Est
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form Node10 CaseGeometry
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def readK (d : Data) (n k : ℕ) : Knot :=
  let wt (w e i : ℕ) := at40 w (e*d.k+i)
  let target (j i : ℕ) := atN d.sb 48 ((n*3+j)*d.k+i)
  let off (i : ℕ) := atN d.B 56 (n*d.k+i)
  ⟨wt d.m n k,wt d.m n (k+1),target 0 k,target 0 (k+1),target 1 k,target 1 (k+1),
   target 2 k,target 2 (k+1),wt d.A (opp d n) k,wt d.A (opp d n) (k+1),
   off k,off (k+1),wt d.w n k,wt d.w n (k+1)⟩

variable {d : Data} {x t : ℝ} {k n : ℕ}

theorem point_w (kn : knots d = true) (h : Piece d x k t) (w n : ℕ) :
    pieceFun d (weight40 d w n) x = blend (at40 w (n*d.k+k)) (at40 w (n*d.k+(k+1))) (1-t) t := by
  rw [h.eval kn]
  unfold pieceMix mixR weight40 blend dot2 unit
  ring

theorem point_b (kn : knots d = true) (h : Piece d x k t) (n : ℕ) :
    pieceFun d (offset56 d n) x = B (readK d n k) (1-t) t := by
  rw [h.eval kn]
  simp only [pieceMix,mixR,offset56,pad,readK,B,dot2,bias]
  ring

theorem point_coord (kn : knots d = true) (h : Piece d x k t) (n j : ℕ) :
    pieceFun d (target48 d n j) x =
    blend (atN d.sb 48 ((n*3+j)*d.k+k)) (atN d.sb 48 ((n*3+j)*d.k+(k+1))) (1-t) t - β := by
  rw [h.eval kn]
  unfold pieceMix mixR target48 blend dot2 unit β
  ring

theorem point_dirs (kn : knots d = true) (h : Piece d x k t) (z : linked d n = true) :
    fees d (2*n) x = dirPos (readK d n k) (mainP d n x) (1-t) t x ∧
    fees d (2*n+1) x = dirNeg (readK d n k) (mainP d n x) (1-t) t x := by
  have x0 : vecAt d n x 0 = pieceFun d (target48 d n 0) x := rfl
  have x1 : vecAt d n x 1 = pieceFun d (target48 d n 1) x := rfl
  have x2 : vecAt d n x 2 = pieceFun d (target48 d n 2) x := rfl
  simp only [fees,dirPos,dirNeg,show 2*n/2=n by omega,show (2*n+1)/2=n by omega,z,
    signD,show 2*n%2=0 by omega,show (2*n+1)%2=1 by omega,if_true,if_false,
    show (1:ℕ)≠0 by decide,one_mul,neg_one_mul,← sub_eq_add_neg,
    billC,billU,billV,billZ,x0,x1,x2,point_coord kn h,point_w kn h,point_b kn h,
    C,X,Y,Z,W,readK]
  constructor <;> trivial

theorem point_dirsA (kn : knots d = true) (h : Piece d x k t) (z : linked d n = false) :
    fees d (2*n) x = dirPosA (readK d n k) (mainP d n x) (1-t) t x ∧
    fees d (2*n+1) x = dirNegA (readK d n k) (mainP d n x) (1-t) t x := by
  simp only [fees,dirPosA,dirNegA,show 2*n/2=n by omega,show (2*n+1)/2=n by omega,z,
    signD,show 2*n%2=0 by omega,show (2*n+1)%2=1 by omega,if_true,if_false,
    Bool.false_eq_true,show (1:ℕ)≠0 by decide,one_mul,neg_one_mul,← sub_eq_add_neg,
    point_w kn h,point_b kn h,W,readK]
  constructor <;> trivial

end
end T31.Node.Est
