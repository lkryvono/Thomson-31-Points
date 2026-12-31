module
public import T31.Normal4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert
noncomputable section

def baseKey (a b c : ℕ) := atN a 12 0 + atN b 12 0*4096 + atN c 12 0*16777216
def stepKey (a : ℕ) := atN a 12 1-atN a 12 0
def neighbors (x r s t : ℕ) (k : ℕ) := match k with
  | 0 => x
  | 1 => x+r
  | 2 => x+s
  | 3 => x+s+r
  | 4 => x+t
  | 5 => x+t+r
  | 6 => x+t+s
  | _ => x+t+s+r
def lookup (a b c : ℕ) := neighbors (baseKey a b c) (stepKey a) (4096*stepKey b) (16777216*stepKey c)

def Ordered (i : ℕ) := i<2^24 ∧ atN i 12 0 ≤ atN i 12 1

theorem rectangle {a b c : ℕ} (u : Ordered a) (v : Ordered b) (w : Ordered c) :
    atN (rect a b c) 12 0 = atN a 12 0 ∧ atN (rect a b c) 12 1 = atN a 12 1 ∧
    atN (rect a b c) 12 2 = atN b 12 0 ∧ atN (rect a b c) 12 3 = atN b 12 1 ∧
    atN (rect a b c) 12 4 = atN c 12 0 ∧ atN (rect a b c) 12 5 = atN c 12 1 := by
  obtain ⟨h,_⟩ := u
  obtain ⟨g,_⟩ := v
  obtain ⟨p,_⟩ := w
  norm_num [rect,fetch]
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem lookup_eq {a b c k : ℕ} (u : Ordered a) (v : Ordered b) (w : Ordered c)
    (hk : k<8) : lookup a b c k + 68719476736 = selectKey (rect a b c) k := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := rectangle u v w
  have t := u.2
  have s := v.2
  have r := w.2
  interval_cases k <;> norm_num [lookup,neighbors,baseKey,stepKey,selectKey,h0,h1,h2,h3,h4,h5] <;> omega
end
end T31.One.Lane
