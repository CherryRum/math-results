import RunNamiDepth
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

def estimate (N : ℕ) (r : ℕ) (a b : ℝ) :=
  RunKaze.weight (atoms N) angle wt a b - (b-a)*r

def inside (N r : ℕ) (a b : ℝ) :=
  2*log r ≤ a ∧ a ≤ b ∧ b ≤ 2*log (r+1:ℕ) ∧
  RunKaze.clear (atoms N) angle a b (radiusAt N (depth N))

theorem span (p : 0 < N) (l : N ≤ r) (v : inside N r a b) :
    b-a ≤ 4*radiusAt N 0 := by
  have i : (0:ℝ) < r := Nat.cast_pos.mpr (p.trans_le l)
  have j : (0:ℝ) < N := by positivity
  have k := log_le_sub_one_of_pos (by positivity : 0 < ((r+1:ℕ):ℝ)/r)
  rw [log_div (by positivity) i.ne'] at k
  have t : ((r+1:ℕ):ℝ)/r - 1 = 1/(r:ℝ) := by push_cast;field_simp;ring
  rw [t] at k
  have e := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) j (Nat.cast_le.mpr l)
  rw [first,pad,show 4*(1/(2*(N:ℝ))) = 2*(1/(N:ℝ)) by ring]
  linarith only [k,e,v.1,v.2.2.1]

theorem sharp (hr : RealWeil) :
    ∀ᶠ N : ℕ in atTop, ∀ P Q : ℕ → ℝ, (∀ i ∈ Ico N (2*N), inside N i (P i) (Q i)) →
      ∑ i ∈ Ico N (2*N), (estimate N i (P i) (Q i))^2 ≤ 102400*(log N)^4 := by
  filter_upwards [uniform hr,depth_le,eventually_gt_atTop 0] with N y z p P Q f
  let K := fun i => tube (speed N i)
  have s (i) (_ : i ≤ depth N) : RunKaze.Shape (K i) (radiusAt N i) :=
    shape_ok (by unfold speed;positivity)
  have d (j) (l : j ≤ depth N) (x : ℕ → ℝ)
      (g : ∀ i ∈ Ico N (2*N), x i ∈ Set.Icc (P i-radiusAt N 0) (Q i+radiusAt N 0)) :
      ∑ i ∈ Ico N (2*N), (radiusAt N j*|RunKaze.smooth (atoms N) angle wt (K j) (x i)-i|)^2 ≤
        1024*(log N)^2 := by
    obtain ⟨a,b⟩ := range_speed p l
    apply y _ a b x
    intro i e
    have w := g i e
    rw [first] at w
    exact ⟨sub_le_sub_right (f i e).1 _ |>.trans w.1,
      w.2.trans (add_le_add_left (f i e).2.2.1 _)⟩
  have u := RunKaze.many s (fun i _ => halves N i) (fun i h => (f i h).2.1)
    (fun i h => span p (mem_Ico.mp h).1 (f i h)) (fun i h => (f i h).2.2.2) d
  refine u.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) z 2)
    (sq_nonneg (log N))]

#print axioms span
#print axioms sharp
end LocalLegendre.RunNami
