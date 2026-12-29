module

public import Mathlib

@[expose] public section

namespace LocalGoldbach.LegendreCertificates

/-- A finite Lucas certificate. Modular exponentiation is checked in the kernel. -/
theorem prime_of_certificate (p a : ℕ) (fs : List ℕ)
    (hprod : fs.prod = p - 1)
    (hprime : ∀ q ∈ fs, q.Prime)
    (hpow : Nat.powMod a (p - 1) p = 1 % p)
    (hsmall : ∀ q ∈ fs, Nat.powMod a ((p - 1) / q) p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · have hmod : a ^ (p - 1) % p = 1 % p := by simpa [Nat.powMod_def] using hpow
    have hc := (ZMod.natCast_eq_natCast_iff' (a ^ (p - 1)) 1 p).2 hmod
    simpa only [Nat.cast_pow, Nat.cast_one] using hc
  · intro q hq hqdiv heq
    have hdiv : q ∣ fs.prod := by rw [hprod]; exact hqdiv
    obtain ⟨r, hr, hqr⟩ := hq.prime.dvd_prod_iff.mp hdiv
    have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq (hprime r hr)).mp hqr
    subst r
    apply hsmall q hr
    rw [Nat.powMod_def]
    apply (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / q)) 1 p).1
    simpa only [Nat.cast_pow, Nat.cast_one] using heq

#print axioms prime_of_certificate

end LocalGoldbach.LegendreCertificates
