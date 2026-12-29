import Conjectures.Goldbach.LocalLegendreRationalEscape
import Conjectures.Goldbach.LocalLegendreSquarefreeRow

/-! Read the prime count from two signed character moments over the geometrically
restricted candidates. The degree-two readout applies even on a prime-free window. -/
noncomputable section
open Finset Real Classical AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.RotatedFactors
open IntervalSieve TwoHoles

def separatedValues (a h : ℕ) (z : ℝ) (Q : ℕ) (D : ℝ) :=
  (squarefreeThree a h z).filter (fun m => ∀ q r : ℕ, lastTwo m.primeFactorsList=some (q,r) →
    ∀s∈slopes Q, D<(Nat.dist (s.1*q) (s.2*r):ℕ))

private theorem readout {m a h : ℕ} {z : ℝ} (ha : 1≤a) (hz : 3<z)
    (hm : m∈squarefreeThree a h z) :
    32-4*signal m-(signal m)^2=(if m.Prime then 36 else 0) := by
  obtain ⟨rough,sf⟩ := mem_filter.mp hm
  obtain ⟨row,len⟩ := mem_filter.mp rough
  obtain ⟨inside,cop⟩ := mem_filter.mp row
  have large := ha.trans_lt (mem_Ioc.mp inside).1
  have nz : m≠0 := by omega
  have two := (prime_dvd_primeProdLT_iff Nat.prime_two).mpr (show (2:ℝ)<z by linarith)
  have three := (prime_dvd_primeProdLT_iff Nat.prime_three).mpr hz
  have six : m.Coprime 6 := Nat.coprime_mul_iff_right.mpr ⟨cop.coprime_dvd_right two,cop.coprime_dvd_right three⟩
  have sig := SquarefreeRow.squarefree_signal large six sf
  have bound : m.primeFactors.card≤3 :=
    (List.toFinset_card_le (l:=m.primeFactorsList)).trans len
  have pos : 0<m.primeFactors.card := card_pos.mpr
    ⟨m.minFac,(Nat.minFac_prime (by omega)).mem_primeFactors (Nat.minFac_dvd _) nz⟩
  by_cases pr : m.Prime
  · rw [if_pos pr,(prime_iff large six).mp pr]; norm_num
  · have miss := (prime_iff large six).not.mp pr
    rw [if_neg pr,sig]
    rw [sig] at miss
    interval_cases k : m.primeFactors.card <;> norm_num at *

/-- The prime count of the whole test interval, using only moments over the
separated candidates. All parameters in the geometric filter are arbitrary. -/
theorem signed_trace_count {a h Q : ℕ} {z D : ℝ} (ha : 1≤a) (hz : 3<z) (cut : z≤(a:ℝ)+1) :
    let T := separatedValues a h z Q D
    36*(((interval a h).filter Nat.Prime).card:ℤ)=
      32*(T.card:ℤ)-4*(∑m∈T,signal m)-(∑m∈T,(signal m)^2) := by
  intro T
  have primes : T.filter Nat.Prime=(interval a h).filter Nat.Prime := by
    ext m
    constructor
    · intro hT
      obtain ⟨hm,pr⟩ := mem_filter.mp hT
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).1,pr⟩
    · intro pm
      obtain ⟨row,pr⟩ := mem_filter.mp pm
      have ml : a+1≤m := (mem_Ioc.mp row).1
      have above : z≤m := cut.trans (by exact_mod_cast ml)
      have cop : m.Coprime (primeProdLT z) := pr.coprime_iff_not_dvd.mpr (fun dv =>
        ((prime_dvd_primeProdLT_iff pr).mp dv).not_ge above)
      have fac := Nat.primeFactorsList_prime pr
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨row,cop⟩,by simp [fac]⟩,(Nat.prime_iff.mp pr).squarefree⟩,
        by simp [fac,lastTwo]⟩,pr⟩
  have sum := sum_congr (s₁:=T) rfl (fun m hm => readout ha hz (mem_filter.mp hm).1)
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum] at sum
  rw [←sum_filter,primes,sum_const,nsmul_eq_mul] at sum
  linarith only [sum]

/-- A strict second-moment deficit from the composite value 36 is
equivalent to the existence of a prime anywhere in the interval. -/
theorem prime_iff_centered_moment {a h Q : ℕ} {z D : ℝ}
    (ha : 1≤a) (hz : 3<z) (cut : z≤(a:ℝ)+1) :
    let T := separatedValues a h z Q D
    (∃ p∈interval a h, p.Prime) ↔ (∑m∈T,(signal m+2)^2)<36*(T.card:ℤ) := by
  intro T
  let P := (interval a h).filter Nat.Prime
  have eqn := signed_trace_count (Q:=Q) (D:=D) ha hz cut (h:=h)
  change 36*(P.card:ℤ)=32*(T.card:ℤ)-4*(∑m∈T,signal m)-(∑m∈T,(signal m)^2) at eqn
  have shift (s : ℤ) : (s+2)^2=s^2+4*s+4 := by ring
  simp_rw [shift,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  have witness : (∃ p∈interval a h, p.Prime) ↔ 0<P.card := by
    simp [P,Finset.card_pos,Finset.Nonempty]
  rw [witness]
  omega

/-- An affine function cannot be positive on the prime trace and
nonpositive on both composite traces. -/
theorem affine_readout_obstruction (A B : ℝ) (semi : A+4*B≤0) (triple : A-8*B≤0) :
    A-2*B≤0 := by linarith

#print axioms signed_trace_count
#print axioms prime_iff_centered_moment
#print axioms affine_readout_obstruction
end LocalLegendre.RotatedFactors
