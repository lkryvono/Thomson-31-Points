module
meta import T31Reader
public import T31.OptExit

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

def presentAt (a : Advice) (s : Run31) (k x y : Nat) :=
  bit (rows (moved a s) x) k y || bit (rows (moved a s) y) k x

def Contained (a : Advice) (s : Run31) (k : Nat) (T : Target) : Prop :=
  ∀ x y, x<31 → y<31 → presentAt a s k x y=true → T.adj x y

variable {T : Target} {v : View} {row : Row} {k x y : Nat}
    {m : Method} {t : Tables31} {Ω : Family} {a : Advice} {s : Run31} {out : Nat → Nat}

theorem contained (agree : agreesAt row (moved a s) k) (p : Proper T t v) (e : Encoded t row v) :
    Contained a s k T := by
  have keepQ : ∀ q : Fin 31, keep (qCol q.val)=true := by decide +kernel
  have dart (x y : Nat) (hx : x<31) (hy : y<31) (used : bit (rows (moved a s) x) k y=true) :
      T.adj x y := by
    rw [rows,if_pos hx] at used
    have read := agree _ (keepQ ⟨x,hx⟩) ⟨y,by omega⟩
    exact p.real.edge ((e.rows x y).mpr ⟨hx,hy,by omega,read.trans used⟩)
  intro x y hx hy h
  rw [presentAt,Bool.or_eq_true] at h
  exact h.elim (dart x y hx hy) (fun u => T.sym (dart y x hy hx u))

theorem clearByEdges (faces : ∀ T v, Ω T v → Proper T t v → obligation t a T)
    (ok : payExcept m t a s out=0)
    (handled : ∀ k, ExitAt m a out k → ∀ T v, Ω T v → Contained a s k T → False) :
    Star.Cleared t Ω s :=
  clearExcept faces ok fun k x _ r T v h p e => handled k x T v h (contained r p e)

end
end T31.Search.Packed.Wild
