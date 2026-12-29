import RunNoriBootstrap

/-! An explicit cubic leading coefficient for unweighted squared interval lengths. -/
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

theorem choose_power (h : 7/48 < R) :
    ∃ η : ℝ, 0 ≤ η ∧ η < 1/2 ∧ (1-η^3)/6 < R := by
  have v : Continuous (fun y : ℝ => (1-y^3)/6) := by fun_prop
  have z := (v.tendsto (1/2)).mono_left (nhdsWithin_le_nhds (s:=Set.Iio ((1:ℝ)/2)))
  have q : (1-((1:ℝ)/2)^3)/6 < R := by linarith
  obtain ⟨η,k,g,l⟩ := (eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and (z.eventually (gt_mem_nhds q)))).exists
  exact ⟨η,le_of_lt g,k,l⟩

theorem normalized (hr : RealWeil) (g : 0 < G) (r : 7/48 < R) :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (q : ℕ → ℕ), shell X G q S → emptyInside S q →
      ∑ i ∈ S, massGap i (q i) < R*(log X)^3 := by
  obtain ⟨η,a,h,v⟩ := choose_power r
  filter_upwards [stage hr g a v,affordable hr g h,scales g h,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop 1] with X z f k p S q w e
  obtain ⟨l,u,c⟩ := eligible p a k.2
  exact z S q w e _ l u c (f S q w e)

theorem relative (hr : RealWeil) (g : 0 < G) (u : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (q : ℕ → ℕ), shell X G q S → emptyInside S q →
      ∀ i ∈ S, (q i:ℝ) ≤ (1+δ)*i := by
  have a := tendsto_natCast_atTop_atTop (R:=ℝ)
  have t := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp a
  filter_upwards [affordable hr g (by norm_num : (1:ℝ)/4 < 1/2),
    t.eventually_ge_atTop (2*G/δ),a.eventually_gt_atTop 0] with X f m p S q v e i l
  obtain ⟨z,c,k,h⟩ := v.1 i l
  have w := (near z c).1
  have x : 0 < (q i:ℝ) := by exact_mod_cast z.trans c
  have b : (q i:ℝ)*rad i (q i) ≤ (X:ℝ)^(1-(1:ℝ)/4) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k) w.le).trans
      ((f S q v e i l).trans (by rw [one_mul];exact Nat.floor_le (by positivity)))
  rw [rpow_sub p,rpow_one,le_div_iff₀ (by positivity),rad,
    show (q i:ℝ)*(((q i:ℝ)-i)/(2*q i)) = ((q i:ℝ)-i)/2 from by field_simp] at b
  change 2*G/δ ≤ (X:ℝ)^((1:ℝ)/4) at m
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (X:ℝ)^((1:ℝ)/4))
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ u).mp m) (Nat.cast_nonneg i : (0:ℝ) ≤ i),b,h]

def sqLen (P Q : ℕ) := ((Q:ℝ)-P)^2

theorem length_bound (p : 0 < P) (v : P < Q) (w : Q ≤ X) (k : (Q:ℝ) ≤ (1+δ)*P) :
    sqLen P Q ≤ 4*(1+δ)*X*massGap P Q := by
  have h : 0 < (Q:ℝ) := by exact_mod_cast p.trans v
  have a : (Q:ℝ)^2 ≤ (1+δ)*P*X := by
    rw [sq];exact mul_le_mul k (Nat.cast_le.mpr w) h.le (h.le.trans k)
  unfold sqLen massGap rad
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),div_pow]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg ((Q:ℝ)-P))]

theorem shell_bound (hr : RealWeil) (g : 0 < G) (r : 7/12 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ) (q : ℕ → ℕ), shell X G q S → emptyInside S q →
      ∑ i ∈ S, sqLen i (q i) < B*X*(log X)^3 := by
  let R := (7/48+B/4)/2
  have s : 7/48 < R := by unfold R;linarith
  have p : 0 < R := by linarith
  let δ := B/(4*R)-1
  have u : 0 < δ := sub_pos.mpr ((one_lt_div (by positivity)).mpr (by unfold R;linarith))
  have b : 4*(1+δ)*R = B := by unfold δ;rw [add_sub_cancel];field_simp
  filter_upwards [normalized hr g s,relative hr g u,eventually_gt_atTop 0]
    with X f l a S q h j
  have t (i) (k : i ∈ S) := length_bound (h.1 i k).1 (h.1 i k).2.1 (h.1 i k).2.2.1 (l S q h j i k)
  refine lt_of_le_of_lt (sum_le_sum t) ?_
  rw [← mul_sum]
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left (f S q h j)
    (by positivity : 0 < 4*(1+δ)*X)) ?_
  linarith only [congrArg (fun m => m*(X:ℝ)*(log X)^3) b]

#print axioms choose_power
#print axioms normalized
#print axioms relative
#print axioms length_bound
#print axioms shell_bound
end LocalLegendre.RunNori
