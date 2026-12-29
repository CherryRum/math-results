import RunNoriIntegrated
import RunNoriLoss

/-! The leading cubic coefficient depends on the smallest scale that is used. -/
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

def quotient (B C G D η t : ℝ) :=
  B*(B/2*((B+C*t)^2*t+((B+C*t)^3-(B*η)^3)/(3*B))+B*G*t^3)+D*t^3

theorem quota (b : 0 < B) (C G D η : ℝ) :
    quotient B C G D η 0 = B^4*(1-η^3)/6 := by
  unfold quotient
  field_simp
  ring

theorem expand (b : 0 < B) (p : 0 < Z) (C G D η : ℝ) :
    quotient B C G D η (1/Z)*Z^3 =
    B*(B/2*((B*Z+C)^2+((B*Z+C)^3-(B*η*Z)^3)/(3*B))+B*G)+D := by
  unfold quotient
  field_simp

theorem bill_limit (b : 0 < B) (c : 0 < C) (h : 0 ≤ η)
    (g : B^4*(1-η^3)/6 < R) (G D : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ J : ℕ, η*log X ≤ log (tick X J) →
      B*(B/2*bill B C X J+B*G)+D < R*(log X)^3 := by
  have v := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have m : Continuous (quotient B C G D η) := by unfold quotient;fun_prop
  have z := (m.tendsto 0).comp ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop v)
  rw [quota b] at z
  filter_upwards [z.eventually (gt_mem_nhds g),v.eventually_gt_atTop 0] with X j p J a
  change 0 < log X at p
  change quotient B C G D η (1/log X) < R at j
  have l := mul_lt_mul_of_pos_right j (pow_pos p 3)
  rw [expand b p] at l
  have r : B*η*log X ≤ tax B C X J := by
    unfold tax
    linarith only [mul_le_mul_of_nonneg_left a b.le,c]
  have q := pow_le_pow_left₀ (by positivity) r 3
  refine lt_of_le_of_lt ?_ l
  unfold bill
  gcongr

theorem parameter (g : (1-η^3)/6 < R) :
    ∃ B : ℝ, 1 < B ∧ B ≤ 2 ∧ B^4*(1-η^3)/6 < R := by
  have k : Continuous (fun t : ℝ => t^4*(1-η^3)/6) := by fun_prop
  have y := (k.tendsto 1).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (1:ℝ)))
  have w : (1:ℝ)^4*(1-η^3)/6 < R := by simpa using g
  obtain ⟨B,a,b,c⟩ := (eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (1:ℝ)<2))).and (y.eventually (gt_mem_nhds w)))).exists
  exact ⟨B,a,le_of_lt b,c⟩

theorem stage (hr : RealWeil) (g : 0 < G) (h : 0 ≤ η) (k : (1-η^3)/6 < R) :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (q : ℕ → ℕ), shell X G q S → emptyInside S q →
      ∀ J : ℕ, 0 < J → J ≤ X → η*log X ≤ log (tick X J) → covered S q X J 1 →
        ∑ i ∈ S, massGap i (q i) < R*(log X)^3 := by
  obtain ⟨B,b,y,r⟩ := parameter k
  have u := zero_lt_one.trans b
  obtain ⟨C,c,z⟩ := integrated hr g b b y
  obtain ⟨D,_,n⟩ := net g (sub_pos.mpr b)
  filter_upwards [z,bill_limit u c h r G D,eventually_gt_atTop 0] with X f m p S q w e J v a j l
  have t : covered S q X J B := fun i s =>
    (l i s).trans (mul_le_mul_of_nonneg_right b.le (Nat.cast_nonneg _))
  have d := n X p S q w e
  rw [show 1+(B-1)=B by ring] at d
  exact d.trans_lt (lt_of_le_of_lt (add_le_add_left
    (mul_le_mul_of_nonneg_left (f S q w J v a t) u.le) D) (m J j))

#print axioms quota
#print axioms expand
#print axioms bill_limit
#print axioms parameter
#print axioms stage
end LocalLegendre.RunNori
