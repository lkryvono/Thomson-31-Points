module
public import T31.WaveParts
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Cert.Wave
theorem eight {d : Data} {t : Tables} {hint : Nat → Nat} {k : Nat}
    (b : endR d k t.span (hint (Nat.add (Nat.add (Nat.mul 128 (Nat.sub d.k 1)) 1) k)) = true)
    (a0 : seg d t hint k 0 16 = true)
    (a1 : seg d t hint k 16 16 = true)
    (a2 : seg d t hint k 32 16 = true)
    (a3 : seg d t hint k 48 16 = true)
    (a4 : seg d t hint k 64 16 = true)
    (a5 : seg d t hint k 80 16 = true)
    (a6 : seg d t hint k 96 16 = true)
    (a7 : seg d t hint k 112 17 = true)
    : strip d t hint k = true := finish (segAdd (segAdd (segAdd (segAdd (segAdd (segAdd (segAdd (a0) a1) a2) a3) a4) a5) a6) a7) b
end Cert.Wave
