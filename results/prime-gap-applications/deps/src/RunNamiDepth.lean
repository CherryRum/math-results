import RunNamiLocal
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

def depth (N : ℕ) := Nat.log 2 (64*N)+1
def speed (N j : ℕ) := 4*(N:ℝ)*2^j
def radiusAt (N j : ℕ) := 2/speed N j

theorem last (p : 0 < N) :
    64*(N:ℝ) < (2:ℝ)^(depth N) ∧ (2:ℝ)^(depth N) ≤ 128*N := by
  constructor
  · exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (64*N)
  have h := Nat.pow_log_le_self 2 (show 64*N ≠ 0 by positivity)
  have e : 2^(depth N) ≤ 128*N := by rw [depth,pow_succ];omega
  exact_mod_cast e

theorem depth_le :
    ∀ᶠ N : ℕ in atTop, (depth N:ℝ)+1 ≤ 2*log N := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 32]
      with N n y
  change 32 ≤ log N at y
  have h := log_le_log (by positivity) (last n).2
  rw [log_pow,log_mul (by norm_num) (by positivity),show (128:ℝ) = 2^7 by norm_num,
    log_pow,Nat.cast_ofNat] at h
  linarith only [h,y,log_two_lt_d9,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (depth N))]

theorem range_speed (p : 0 < N) (e : j ≤ depth N) :
    4*(N:ℝ) ≤ speed N j ∧ speed N j ≤ 512*(N:ℝ)^2 := by
  have u := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) e).trans (last p).2
  exact ⟨le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)),
    by unfold speed;linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) N)]⟩

theorem halves (N i : ℕ) : radiusAt N i = 2*radiusAt N (i+1) := by
  rw [radiusAt,radiusAt,speed,speed,pow_succ,← mul_assoc,div_mul_eq_div_div]
  ring

theorem first (N : ℕ) : radiusAt N 0 = pad N := by
  simp only [radiusAt,speed,pow_zero,mul_one,pad]
  ring

theorem fine (p : 0 < N) :
    radiusAt N (depth N) ≤ 1/(128*(N:ℝ)^2) := by
  rw [radiusAt,speed,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (last p).1.le (Nat.cast_nonneg (α:=ℝ) N)]

#print axioms last
#print axioms depth_le
#print axioms range_speed
#print axioms halves
#print axioms first
#print axioms fine
end LocalLegendre.RunNami
