import Erdos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SignedGiuga
open Giuga.Divisor Finset

def S (d : ℕ) : ℚ := ∑ p ∈ d.primeFactors, (1 : ℚ) / p

theorem S_mul {a b : ℕ} (h : Squarefree (a*b)) : S (a*b) = S a + S b := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h.ne_zero
  unfold S
  rw [Nat.primeFactors_mul ha hb, sum_union (Nat.coprime_of_squarefree_mul h).disjoint_primeFactors]

/-- Witness that the remaining prime factors are large compared to the
square of the factor to be recovered. The integer k is fixed in a group. -/
structure Candidate (e k : ℤ) (C Q K w m : ℕ) : Prop where
  valid : Test (C*w*m) e
  level : S (C*w*m) - (e : ℚ) / (C*w*m : ℕ) = k
  cutoff : Q ≤ C*w*m
  rough : ∀ p ∈ m.primeFactors, Q ≤ p
  count : m.primeFactors.card ≤ K

theorem tail_error {e k : ℤ} {C Q K w m : ℕ} (he : e = 1 ∨ e = -1) (hq : 0 < Q)
    (hc : Candidate e k C Q K w m) :
    |((k:ℚ) - S C) - S w| ≤ (K+1:ℚ) / Q := by
  have hn := hc.cutoff
  have sq := Giuga.Divisor.squarefree he hc.valid
  have sq' := sq.squarefree_of_dvd (dvd_mul_right (C*w) m)
  have hx := hc.level
  rw [S_mul sq,S_mul sq'] at hx
  have hq' : (0:ℚ) < Q := by positivity
  have hb : S m ≤ (K:ℚ)/Q := by
    calc
      _ ≤ ∑ _p ∈ m.primeFactors, (1:ℚ)/Q := by
        refine sum_le_sum (fun p hp => ?_)
        exact one_div_le_one_div_of_le hq' (by exact_mod_cast hc.rough p hp)
      _ = (m.primeFactors.card:ℚ)/Q := by
        rw [sum_const,nsmul_eq_mul,mul_one_div]
      _ ≤ (K:ℚ)/Q := div_le_div_of_nonneg_right (by exact_mod_cast hc.count) hq'.le
  have he' : |(e:ℚ) / (C*w*m:ℕ)| ≤ 1/(Q:ℚ) := by
    have h : |(e:ℚ)| = 1 := by rcases he with h|h <;> simp [h]
    rw [abs_div,h,abs_of_nonneg (Nat.cast_nonneg _)]
    exact one_div_le_one_div_of_le hq' (by exact_mod_cast hn)
  have hn' : 0 ≤ S m := sum_nonneg (fun _ _ => by positivity)
  rw [abs_le] at he' ⊢
  rw [add_div]
  constructor <;> linarith

theorem ratio_unique {u v : ℕ} (hu : Squarefree u) (hv : Squarefree v)
    (h : |S u - S v| * (u : ℚ) * v < 1) : u = v := by
  have hu' := hu.ne_zero
  have hv' := hv.ne_zero
  have hpu : (0:ℚ) < u := by positivity
  have hpv : (0:ℚ) < v := by positivity
  have eq : (S u - S v) * (u:ℚ) * v =
      (numerator u:ℚ) * v - (numerator v:ℚ) * u := by
    unfold S
    rw [← numerator_ratio hu',← numerator_ratio hv']
    field_simp
  rw [← abs_of_pos hpu, ← abs_of_pos hpv, ← abs_mul, ← abs_mul, eq, abs_lt] at h
  have h₁ : (numerator u:ℚ)*v < (numerator v:ℚ)*u + 1 := by linarith
  have h₂ : (numerator v:ℚ)*u < (numerator u:ℚ)*v + 1 := by linarith
  have h₃ : numerator u*v < numerator v*u + 1 := by exact_mod_cast h₁
  have h₄ : numerator v*u < numerator u*v + 1 := by exact_mod_cast h₂
  have hx : numerator u*v = numerator v*u := by omega
  exact Nat.dvd_antisymm ((numerator_coprime hu).dvd_of_dvd_mul_left
    (hx.symm ▸ dvd_mul_left u (numerator v))) ((numerator_coprime hv).dvd_of_dvd_mul_left
    (hx ▸ dvd_mul_left v (numerator u)))

/-- No enumeration of the small omitted factor is necessary. -/
theorem recover {e k : ℤ} {C Q K u v a b : ℕ} (he : e = 1 ∨ e = -1)
    (hu : Candidate e k C Q K u a) (hv : Candidate e k C Q K v b)
    (hs : 2*(K+1)*u*v < Q) : u = v := by
  have hq : 0 < Q := by omega
  have h₁ := tail_error he hq hu
  have h₂ := tail_error he hq hv
  rw [abs_le] at h₁ h₂
  have ha : |S u - S v| ≤ 2 * ((K+1:ℚ) / Q) := by
    rw [abs_le]; constructor <;> linarith
  apply ratio_unique ((Giuga.Divisor.squarefree he hu.valid).squarefree_of_dvd
    (dvd_mul_of_dvd_left (dvd_mul_left u C) a))
    ((Giuga.Divisor.squarefree he hv.valid).squarefree_of_dvd
    (dvd_mul_of_dvd_left (dvd_mul_left v C) b))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg u)) (Nat.cast_nonneg v)) ?_
  have hq' : (0:ℚ) < Q := by positivity
  have hs' : 2*((K:ℚ)+1)*u*v < Q := by exact_mod_cast hs
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact (div_lt_one hq').mpr hs'

#print axioms tail_error
#print axioms ratio_unique
#print axioms recover

end SignedGiuga
