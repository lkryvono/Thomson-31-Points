module
public import T31.TopN

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Z
open Zonal Cert.Z
noncomputable section

def epsD (u : ℕ) := 2*u*u
def facD (u n k : ℕ) := epsD u * epsD u * mu n k
def jumpD (u k v : ℕ) := 2*(k+1)*epsD u*v
def corrD (u o : ℕ) := (2*epsD u-o)*o
def posD (u o k p q b : ℕ) := p * jumpD u k (epsD u) + q * jumpD u k o + b * corrD u o

theorem downAlg {k n u o d p q a b : ℕ} (hk : k < n)
    (hu : 0 < u) (ho : o ≤ 2*epsD u) (x : ℝ) (ax : (epsD u:ℝ)*(1-x)=o)
    (hp : (p:ℝ)-q = d * D n (k+1) x)
    (ha : (a:ℝ)-b = d * D n (k+2) x) :
    (posD u o k p q b:ℝ)-posD u o k q p a = ((d*facD u n k:ℕ):ℝ)*D n k x := by
  unfold posD jumpD corrD facD
  rw [Nat.cast_mul (m:=d),Nat.cast_mul (n:=mu n k),mu_real hk.le]
  push_cast [Nat.cast_sub ho]
  rw [← ax]
  linear_combination
    2 * ((k:ℝ)+1)*(epsD u:ℝ)^2*x*hp -
    (1-x^2)*(epsD u:ℝ)^2*ha - (d:ℝ)*(epsD u:ℝ)^2*D_rec hk.le x

theorem endAlg {n u r d p q a b t : ℕ} (hu : 0 < u)
    (hp : (p:ℝ)-q = d * Z n 1 ((r:ℝ)/u))
    (ha : (a:ℝ)-b = d * Z n 2 ((r:ℝ)/u)) :
    (((r*r*a+u*u*q)*t:ℕ):ℝ) - ((r*r*b+u*u*p)*t:ℕ) =
      ((d*t:ℕ):ℝ) * (u:ℝ)^2 * P2 n ((r:ℝ)/u) := by
  push_cast
  unfold P2
  have t2 : 0 < (u:ℝ) := by positivity
  have w : (u:ℝ)^2*((r:ℝ)/u)^2 = (r:ℝ)^2 := by field_simp
  linear_combination (r:ℝ)^2*t*ha - (u:ℝ)^2*t*hp - (d:ℝ)*t*Z n 2 ((r:ℝ)/u)*w

end
end T31.One.Z
