module
meta import T31Reader
public import T31.StarNet

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

structure Checked (a : Job) : Prop where
  active : a.s.active = a.all
  has : nz a.w a.v = a.all
  starts : a.head = a.heads
  next : cut (a.prev ^^^ a.todo) a.head = 0
  stop : a.rest >>> ((a.w-1)*32) = 0
  todo : Small a.w a.todo
  first : Small a.w a.x.first
  second : Small a.w a.x.second
  fee : Small a.w a.fee
  height : a.h = count a.w a.nv
  pos : flip a.w (nz a.w a.h) = 0
  pair : a.edge = 0
  step : ∀ j, j<8 → a.guard j=0
  done : a.nv = a.seen 8
  price : over a.w a.fee (a.o*10000001)=0
  paid : a.enough = 0

variable {a : Job}
theorem checks (e : a.err=0) : Checked a := by
  have b : a.bad 8=0 := leftZero (leftZero (leftZero e))
  have b1 (j : Nat) (hj : j ≤ 8) : a.bad j=0 := by
    suffices ∀ n k, a.bad n=0 → k≤n → a.bad k=0 from this 8 _ b hj
    intro n
    induction n with
    | zero => intro k _ h; rwa [show k=0 by omega]
    | succ n ih =>
      intro k ok hk
      by_cases q : k=n+1
      · exact q.symm ▸ ok
      refine ih k ?_ (by omega)
      cases n with
      | zero => exact leftZero (leftZero ok)
      | succ n => exact leftZero ok
  have zero := b1 0 (by decide)
  have p : a.prep=0 := leftZero (leftZero (leftZero (leftZero zero)))
  have r : a.ready=0 := rightZero (leftZero (leftZero (leftZero zero)))
  have l : a.small=0 := rightZero (leftZero (leftZero zero))
  have z : a.close=0 := rightZero zero
  have sm := protectedLanes (w:=a.w) (rightZero l)
  have st := smaller (smaller sm).1
  refine ⟨(xorMatch (rightZero (leftZero p))).symm,(xorMatch (rightZero p)).symm,
    xorMatch (leftZero (leftZero r)),rightZero (leftZero r),rightZero r,
    st.2,(smaller st.1).1,(smaller st.1).2,(smaller sm).2,xorMatch (leftZero z),
    rightZero z,rightZero (b1 1 (by decide)),?_,xorMatch (rightZero (leftZero (leftZero e))),
    rightZero (leftZero e),rightZero e⟩
  intro j hj
  cases j with
  | zero => exact rightZero (leftZero (b1 1 (by decide)))
  | succ j => exact rightZero (b1 (j+2) hj)
end
end T31.Search.Packed.Star
