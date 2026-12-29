import RunNamiHigher
noncomputable section
namespace LocalLegendre.RunNami
open Finset Filter MeasureTheory PrimeGaps
open scoped Topology Classical ContDiff ComplexConjugate Real ArithmeticFunction
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {m : ℝ → ℂ} {T D E c h : ℝ} {S : Finset ℕ} {b x : ℕ → ℝ}
open PrimeGaps.PositiveSide
variable {k : ℝ → ℂ}
open Wings Real
variable {r n H M N : ℕ} {δ ε : ℝ}
variable {B : ℝ}
variable {G : ℝ} {s : ℕ}
open RunClove RunThyme RunTulsi
variable (φ ψ : ContDiffBump (0:ℝ))
variable {U V : ℝ}
variable (F : ℕ → ContDiffBump (0:ℝ))
variable {L w : ℕ → ℝ}
variable {len : ℕ → ℕ}
variable {C : ℝ}

variable {A α : ℝ} {i : ℕ}

variable {u v z : ℝ} {q j : ℕ}

variable {J K : ℕ} {a b : ℝ} {P Q : ℕ → ℝ}

def candidates (J K : ℕ) := (Ioc J K).filter Nat.Prime

theorem single (d : 4 ≤ r) (h : n ∈ primes r 1) :
    |wt n-2*log r/r| ≤ 2*log r/(r:ℝ)^2 := by
  have p : 0 < r := by omega
  have v : 0 < (r:ℝ) := by positivity
  have z := (RunHaru.prime_angle p h).2
  rw [Nat.cast_add,Nat.cast_one] at z
  obtain ⟨e,i⟩ := mem_filter.mp h
  obtain ⟨l,u⟩ := mem_Ioo.mp e
  have w : (r:ℝ) ≤ √n := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
    (by exact_mod_cast l.le)
  have t : log n ≤ 2*log (r+1:ℕ) := by
    have f := log_le_log (Nat.cast_pos.mpr i.pos)
      (show (n:ℝ) ≤ ((r+1:ℕ):ℝ)^2 by exact_mod_cast u.le)
    rwa [log_pow,Nat.cast_ofNat] at f
  have g : wt n ≤ 2*(log r+1/r)/r :=
    div_le_div₀ (by have := log_natCast_nonneg r;positivity)
      (ArithmeticFunction.vonMangoldt_le_log.trans
        (t.trans (by linarith only [log_next p]))) v w
  rw [abs_le]
  constructor
  · apply le_trans _ (sub_le_sub_right z (2*log r/r))
    field_simp
    linarith only [(tall d).1]
  refine (sub_le_sub_right g _).trans ?_
  field_simp
  linarith only [(tall d).1]

theorem small_card (v : Segment r J K) : (candidates J K).card ≤ 2*r := by
  have k := v.2.2
  have y := v.1
  have h := card_filter_le (Ioc J K) Nat.Prime
  rw [Nat.card_Ioc] at h
  have z : K ≤ J+2*r := by nlinarith
  unfold candidates
  omega

theorem primes_error (d : 4 ≤ r) (v : Segment r J K) :
    |(∑ n ∈ candidates J K, wt n)-(candidates J K).card*(2*log r/r)| ≤ 4*log r/r := by
  have p : 0 < r := by omega
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have y (n) (h : n ∈ candidates J K) : n ∈ primes r 1 := by
    obtain ⟨e,i⟩ := mem_filter.mp h
    obtain ⟨l,u⟩ := mem_Ioc.mp e
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨v.1.trans_lt l,u.trans_lt v.2.2⟩,i⟩
  refine (sum_le_sum fun i e => single d (y i e)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have b : ((candidates J K).card:ℝ) ≤ 2*r := by exact_mod_cast small_card v
  refine (mul_le_mul_of_nonneg_right b (by have := log_natCast_nonneg r;positivity :
    0 ≤ 2*log r/(r:ℝ)^2)).trans ?_
  exact le_of_eq (by field_simp;ring)

#print axioms single
#print axioms small_card
#print axioms primes_error
end LocalLegendre.RunNami
