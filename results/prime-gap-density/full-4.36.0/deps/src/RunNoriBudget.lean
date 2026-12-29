import RunNoriFrame
import RunNoriDeficit

/-! A scale-resolved estimate on any fixed multiplicative shell. -/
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

theorem positive_region (g : 0 < G) : ∀ᶠ X : ℕ in atTop,
    0 < X ∧ ∀ i : ℕ, (X:ℝ) ≤ G*i → 1 ≤ log i := by
  filter_upwards [eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (G * exp 1)] with X p q
  refine ⟨p,fun i y => ?_⟩
  have k := le_of_mul_le_mul_left (q.trans y) g
  exact (le_log_iff_exp_le ((exp_pos _).trans_le k)).mpr k

theorem room (g : 0 < G) (d : 0 < D) (t : 0 < T) {v : ℝ}
    (p : v ≤ T*D*(D+2*G^2)) :
    4/T*v ≤ (2*D+4*G^2)^2 := by
  refine (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ 4/T)).trans ?_
  rw [show 4/T*(T*D*(D+2*G^2)) = 4*D*(D+2*G^2) from by field_simp]
  linarith only [mul_pos d (sq_pos_of_pos g),pow_pos g 4]

theorem budget (hr : RealWeil) (g : 0 < G) (a : 1 ≤ A) (b : 1 < B) (y : B ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (S : Finset ℕ) (q : ℕ → ℕ) (T : ℝ) (L : ℕ → ℝ),
      shell X G q S → 1 ≤ T →
      (∀ i ∈ S, 1 ≤ L i ∧ L i ≤ A*T ∧ 1/L i+1/T = rad i (q i)) →
      4/T*(∑ i ∈ S, weight i (q i)^2/L i) ≤ (B*log T+C)^2 := by
  have c := zero_lt_one.trans_le a
  have v := zero_lt_one.trans b
  let ψ : ContDiffBump (0:ℝ) := ⟨1/B,1,by positivity,by rw [div_lt_iff₀ v];linarith⟩
  have o : ψ.rOut = 1 := rfl
  have f : 1/ψ.rIn = B := by dsimp [ψ];field_simp
  obtain ⟨C,hc,z⟩ := uniform_diag ψ hr
  have l := log_nonneg a
  refine ⟨B*log A+2*C+4*G^2,by positivity,?_⟩
  filter_upwards [positive_region g] with X e S q T L h t k
  have pt := zero_lt_one.trans_le t
  have w := le_mul_of_one_le_left pt.le a
  have m := log_nonneg (t.trans w)
  let D := B/2*log (A*T)+C
  have pd : 0 < D := by unfold D; positivity
  have d (U : ℝ) (u : 1 ≤ U) (j : U ≤ A*T) :
      readout (kernel (shrink ψ U) (shrink ψ U)) 0 ≤ U*D := by
    have u' := zero_lt_one.trans_le u
    refine (z U u).trans (mul_le_mul_of_nonneg_left ?_ u'.le)
    rw [show 1/(2*ψ.rIn) = B/2 from by rw [← f];ring]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (log_le_log u' j) (by positivity)) _
  let E := S.filter (fun i => 0 < deficit i (q i))
  have sub : E ⊆ S := filter_subset _ _
  have r : shell X G q E := ⟨fun i j => h.1 i (sub j),fun i j n u => h.2 i (sub j) n (sub u)⟩
  have bounds (i) (j : i ∈ E) : 1 ≤ L i ∧ L i ≤ A*T ∧ 1/L i ≤ rad i (q i) := by
    obtain ⟨s₁,s₂,s₃⟩ := k i (sub j)
    exact ⟨s₁,s₂,s₃ ▸ le_add_of_nonneg_right (by positivity)⟩
  have u (i) (j : i ∈ E) :
      deficit i (q i) ≤ readout (kernel (shrink ψ (L i)) (shrink ψ T)) (mid i (q i)) := by
    obtain ⟨a₁,a₂,_,a₃⟩ := r.1 i j
    obtain ⟨b₁,_,b₃⟩ := k i (sub j)
    exact signal ψ hr o f y pt (zero_lt_one.trans_le b₁) a₁ a₂ b₃ (e.2 i a₃)
  have s : ∀ i ∈ E, 0 ≤ deficit i (q i) := fun i j => (mem_filter.mp j).2.le
  have j := room g pd pt (frame ψ hr o e.1 g r d pd t w bounds s u)
  rw [show 2*D+4*G^2 = B*log T+(B*log A+2*C+4*G^2) by
    unfold D;rw [log_mul c.ne' pt.ne'];ring] at j
  refine le_trans (le_of_eq ?_) j
  unfold E
  rw [sum_filter]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold weight
  split
  next l => rw [max_eq_left l.le]
  next l => simp [max_eq_right (le_of_not_gt l)]

#print axioms positive_region
#print axioms room
#print axioms budget
end LocalLegendre.RunNori
