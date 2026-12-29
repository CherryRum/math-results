import RunNoriLimit

/-! First allow every scale. The resulting coarse bound eliminates all scales
below X^η with η<1/2 in a second application. -/
noncomputable section
namespace LocalLegendre.RunNori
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
open RunClove RunThyme
variable (φ ψ : ContDiffBump (0:ℝ))
variable {U V : ℝ}
variable (F : ℕ → ContDiffBump (0:ℝ))
variable {L w : ℕ → ℝ}
variable {len : ℕ → ℕ}
variable {C : ℝ}
open RunTulsi
variable {P Q X i j : ℕ} {q : ℕ → ℕ} {A R Y : ℝ}
variable {α ξ : ℝ} {J : ℕ}
variable {η Z : ℝ}

theorem coarse (hr : RealWeil) (g : 0 < G) :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (q : ℕ → ℕ), shell X G q S → emptyInside S q →
      ∑ i ∈ S, massGap i (q i) < (log X)^3 := by
  filter_upwards [stage hr g (le_refl (0:ℝ)) (by norm_num : (1-(0:ℝ)^3)/6 < 1),
    eventually_gt_atTop 0] with X k p S q v y
  have h : 0 < (X:ℝ) := by exact_mod_cast p
  have w : covered S q X X 1 := by
    intro i t
    rw [one_mul]
    exact mul_le_of_le_one_right h.le (near (v.1 i t).1 (v.1 i t).2.1).2.1
  simpa using k S q v y X p le_rfl (by simp [tick,h.ne']) w

theorem scales (g : 0 < G) (l : η < 1/2) :
    ∀ᶠ X : ℕ in atTop, 4*G*(log X)^3 ≤ (X:ℝ)^(1-2*η) ∧ 2 ≤ (X:ℝ)^(1-η) := by
  have z := tendsto_natCast_atTop_atTop (R:=ℝ)
  have p : 0 < 1-2*η := by linarith
  have y := isLittleO_log_rpow_rpow_atTop (3:ℕ) p
  filter_upwards [z.eventually (y.bound (by positivity : 0 < 1/(4*G))),
    (tendsto_rpow_atTop (by linarith : 0 < 1-η) |>.comp z).eventually_ge_atTop 2]
    with X b m
  refine ⟨?_,m⟩
  have t := rpow_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X) (1-2*η)
  simp only [rpow_natCast,Real.norm_eq_abs,abs_of_nonneg t,
    abs_of_nonneg (pow_nonneg (log_natCast_nonneg X) 3)] at b
  field_simp at b
  linarith only [b]

def limitIndex (X : ℕ) (η : ℝ) := ⌊(X:ℝ)^(1-η)⌋₊

theorem eligible (p : 1 ≤ (X:ℝ)) (e : 0 ≤ η) (u : 2 ≤ (X:ℝ)^(1-η)) :
    0 < limitIndex X η ∧ limitIndex X η ≤ X ∧ η*log X ≤ log (tick X (limitIndex X η)) := by
  have f : 1 ≤ limitIndex X η := Nat.le_floor (by norm_num;linarith)
  have h : 0 < (X:ℝ) := zero_lt_one.trans_le p
  have k : ((limitIndex X η):ℝ) ≤ (X:ℝ)^(1-η) := Nat.floor_le (by positivity)
  have v : ((limitIndex X η):ℝ) ≤ X := k.trans (rpow_le_self_of_one_le p (by linarith))
  have t : 0 < ((limitIndex X η):ℝ) := Nat.cast_pos.mpr f
  refine ⟨f,Nat.cast_le.mp v,?_⟩
  have d := log_le_log t k
  rw [log_rpow h] at d
  rw [tick,log_div h.ne' t.ne']
  linarith only [d]

theorem affordable (hr : RealWeil) (g : 0 < G) (l : η < 1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (q : ℕ → ℕ), shell X G q S → emptyInside S q →
      covered S q X (limitIndex X η) 1 := by
  filter_upwards [coarse hr g,scales g l,eventually_gt_atTop 0] with X a y p S q v m i t
  obtain ⟨z,u,_,h⟩ := v.1 i t
  have e := (near z u).1
  have c : massGap i (q i) ≤ (log X)^3 :=
    (single_le_sum (f:=fun r => massGap r (q r)) (fun _ _ => sq_nonneg _) t).trans (a S q v m).le
  have b : 0 < (X:ℝ) := by exact_mod_cast p
  have w : (X*rad i (q i))^2 ≤ ((X:ℝ)^(1-η)/2)^2 := by
    have j : ((X:ℝ)^(1-η))^2 = (X:ℝ)*(X:ℝ)^(1-2*η) := by
      rw [← rpow_mul_natCast b.le,(show (1-η)*(↑(2:ℕ):ℝ) = 1+(1-2*η) by push_cast;ring),
        rpow_add b,rpow_one]
    rw [div_pow,j]
    unfold massGap at c
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg i)] at c
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (X:ℝ)*(rad i (q i))^2 by positivity),
      mul_le_mul_of_nonneg_left c (show 0 ≤ (X:ℝ)*G by positivity),
      mul_le_mul_of_nonneg_left y.1 b.le]
  rw [one_mul]
  refine (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) w).trans ?_
  unfold limitIndex
  linarith only [y.2,Nat.lt_floor_add_one ((X:ℝ)^(1-η))]

#print axioms coarse
#print axioms scales
#print axioms eligible
#print axioms affordable
end LocalLegendre.RunNori
