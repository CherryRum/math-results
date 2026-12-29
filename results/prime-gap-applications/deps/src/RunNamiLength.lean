import RunNamiPrimes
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

theorem upper_log (d : 0 < a) (h : a ≤ b) : a*(log b-log a) ≤ b-a := by
  have w := d.trans_le h
  have e := log_le_sub_one_of_pos (div_pos w d)
  rw [log_div w.ne' d.ne'] at e
  have t := mul_le_mul_of_nonneg_left e d.le
  rwa [mul_sub a (b/a),mul_div_cancel₀ _ d.ne',mul_one] at t

theorem length (p : 0 < r) (v : Segment r J K) :
    |(cut K-cut J)*r - ((K:ℝ)-J)/r| ≤ 6/r := by
  obtain ⟨l,y,u,_⟩ := midpoints p v
  have s : (0:ℝ) < r := by positivity
  have z : 0 ≤ cut K-cut J := sub_nonneg.mpr (log_le_log (half_pos J) y)
  have f : half K-half J = (K:ℝ)-J := by unfold half;ring
  have i := dist _ _ _ (half_pos J) y u
  have j := (mul_le_mul_of_nonneg_right l z).trans (upper_log (half_pos J) y)
  rw [f,Nat.cast_add,Nat.cast_one] at i
  rw [f] at j
  have t := log_le_log (by positivity) l
  have k := log_le_log (half_pos K) u
  rw [log_pow,Nat.cast_ofNat] at t k
  change (K:ℝ)-J ≤ ((r:ℝ)+1)^2*(cut K-cut J) at i
  have q : cut K-cut J ≤ 2/r := by
    unfold cut
    rw [show 2/(r:ℝ)=2*(1/r) by ring]
    linarith only [t,k,log_next p]
  have e : cut K-cut J ≤ 2 :=
    q.trans (div_le_self (by norm_num) (by exact_mod_cast p))
  rw [abs_le]
  have w := (le_div_iff₀ s).mp q
  have b := (div_mul_cancel₀ ((K:ℝ)-J) s.ne')
  have g := div_mul_cancel₀ (6:ℝ) s.ne'
  constructor <;> apply le_of_mul_le_mul_right _ s <;> linarith only [i,j,w,b,g,e]

#print axioms upper_log
#print axioms length
end LocalLegendre.RunNami
