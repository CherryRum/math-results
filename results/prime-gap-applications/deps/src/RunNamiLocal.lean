import RunNamiTrace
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

theorem price (hr : RealWeil) (c : 8 ≤ N) (t : 4*(N:ℝ) ≤ T) (d : 0 < D)
    (p : readout (kernel φ φ) 0 ≤ T*D) (a : φ.rOut+φ.rOut ≤ pad N)
    (l : ∀ i ∈ Ico N (2*N), localAt N i (x i)) :
    ∑ i ∈ Ico N (2*N), (2/T*|RunKaze.smooth (atoms N) angle wt (shape φ) (x i)-i|)^2 ≤
      64*D*(D+16)+72 := by
  have f := grid φ hr (by omega) t d p a l
  have y (i : ℕ) (e : i ∈ Ico N (2*N)) := square
    (compare φ c (mem_Ico.mp e).1 (mem_Ico.mp e).2 a (l i e)) (2/T)
  have z := sum_le_sum y
  rw [sum_add_distrib,← mul_sum,sum_const,Nat.card_Ico,show 2*N-N=N by omega,nsmul_eq_mul] at z
  have n : (8:ℝ) ≤ N := by exact_mod_cast c
  have h : 0 < T := by linarith
  have j : (N:ℝ)*(72*(2/T)^2) ≤ 72 := by
    rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [n,t,sq_nonneg (T-1),sq_nonneg ((N:ℝ)-1)]
  unfold val at f
  linarith only [z,f,j]

def standard : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
def tube (T : ℝ) := shape (shrink standard T)

theorem radius (p : 0 < T) :
    (shrink standard T).rOut+(shrink standard T).rOut = 2/T := by
  rw [outside standard p,← add_div]
  norm_num [standard]

theorem shape_ok (p : 0 < T) : RunKaze.Shape (tube T) (2/T) :=
  normalized (shrink standard T) (by positivity) (radius p).le

theorem uniform (hr : RealWeil) :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, 4*(N:ℝ) ≤ T → T ≤ 512*(N:ℝ)^2 →
      ∀ x : ℕ → ℝ, (∀ i ∈ Ico N (2*N), localAt N i (x i)) →
      ∑ i ∈ Ico N (2*N), (2/T*|RunKaze.smooth (atoms N) angle wt (tube T) (x i)-i|)^2 ≤
        1024*(log N)^2 := by
  obtain ⟨B,_,g⟩ := uniform_diag standard hr
  have z := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 8,z.eventually_ge_atTop 16,
    z.eventually_ge_atTop (log 512+B)] with N n w j T l e x h
  change 16 ≤ log N at w
  change log 512+B ≤ log N at j
  have y : (8:ℝ) ≤ N := by exact_mod_cast n
  have a : 1 ≤ T := by linarith only [y,l]
  have u : 0 < T := by linarith
  have i : 0 < N := by omega
  have f := log_le_log u e
  rw [log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at f
  have d : readout (kernel (shrink standard T) (shrink standard T)) 0 ≤ T*(3*log N) := by
    refine (g T a).trans (mul_le_mul_of_nonneg_left ?_ u.le)
    norm_num [standard]
    linarith only [f,j]
  refine (price _ hr n l (by linarith : 0 < 3*log N) d
    ((radius u).le.trans (width i l)) h).trans ?_
  nlinarith only [w]

#print axioms price
#print axioms radius
#print axioms shape_ok
#print axioms uniform
end LocalLegendre.RunNami
