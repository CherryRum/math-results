import RunTulsiBudget
noncomputable section
namespace LocalLegendre.RunSora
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

theorem arbitrary (hr : RealWeil) (o : φ.rOut = 1) (p : 0 < N) (g : pack N len S)
    (d : ∀ U : ℝ, 1 ≤ U → U ≤ A*N →
      readout (kernel (shrink φ U) (shrink φ U)) 0 ≤ U*D) (pd : 0 < D)
    (t : 1 ≤ T) (t' : T ≤ A*N)
    (bounds : ∀ i ∈ S, 1 ≤ L i ∧ L i ≤ A*N ∧ 1/L i ≤ radius len i)
    (v : ∀ i ∈ S, 0 ≤ w i)
    (u : ∀ i ∈ S, w i ≤ readout (kernel (shrink φ (L i)) (shrink φ T)) (spot (len i) i)) :
    (∑ i ∈ S, (w i)^2/L i) ≤ T*D*(D+8) := by
  have a (i) (j : i ∈ S) : 0 < L i := zero_lt_one.trans_le (bounds i j).1
  have e (i) (j : i ∈ S) : (shrink φ (L i)).rOut ≤ radius len i := by
    rw [outside φ (a i j),o];exact (bounds i j).2.2
  exact bessel (shrink φ T) (fun i => shrink φ (L i)) (x:=fun i => spot (len i) i) hr (d T t t')
    (fun i j => d _ (bounds i j).1 (bounds i j).2.1) pd (by norm_num)
    (off _ hr p g e) a (sum_radius p g (fun i j => (bounds i j).2.2)) v u


def scales (A : ℝ) (N : ℕ) (S : Finset ℕ) (len : ℕ → ℕ) (T : ℝ) (L : ℕ → ℝ) :=
  1 ≤ T ∧ T ≤ A*N ∧ (∀ i ∈ S, 1 ≤ L i ∧ L i ≤ A*N ∧ 1/L i+1/T = radius len i)

theorem envelope (hr : RealWeil) (hp : 0 < A) (g : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (S : Finset ℕ) (len : ℕ → ℕ) (T : ℝ) (L : ℕ → ℝ),
      pack N len S → scales A N S len T L →
      (∑ i ∈ S, spent N i (len i) T (L i) ε) ≤ ((1+2*ε)*log N)^2 := by
  let ψ : ContDiffBump (0:ℝ) := ⟨1/(1+ε),1,by positivity,by
    rw [div_lt_iff₀ (by positivity)];linarith⟩
  have r : ψ.rOut = 1 := rfl
  have b : 1/ψ.rIn = 1+ε := by dsimp [ψ];field_simp
  obtain ⟨C,c,k⟩ := uniform_diag ψ hr
  have z := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [signal ψ hr r b g,eventually_gt_atTop 0,
    (tendsto_log_atTop.comp z).eventually_ge_atTop (((1+ε)*log A+2*C+16)/ε)]
    with N j p h S len T L y a
  have f : 0 < (N:ℝ) := Nat.cast_pos.mpr p
  have pt : 0 < T := zero_lt_one.trans_le a.1
  have pl (i) (l : i ∈ S) : 0 < L i := zero_lt_one.trans_le (a.2.2 i l).1
  let D := (1+ε)/2*log (A*N)+C
  have l : 0 ≤ log (A*N) := log_nonneg (a.1.trans a.2.1)
  have d : 0 < D := by unfold D;positivity
  have m : 2*D+16 ≤ (1+2*ε)*log N := by
    change ((1+ε)*log A+2*C+16)/ε ≤ log N at h
    unfold D
    rw [log_mul hp.ne' f.ne']
    linarith only [(div_le_iff₀ g).mp h]
  have i₀ (U : ℝ) (u : 1 ≤ U) (v : U ≤ A*N) :
      readout (kernel (shrink ψ U) (shrink ψ U)) 0 ≤ U*D := by
    have t := zero_lt_one.trans_le u
    refine (k U u).trans (mul_le_mul_of_nonneg_left ?_ t.le)
    rw [show 1/(2*ψ.rIn) = (1+ε)/2 from by rw [← b];ring]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (log_le_log t v) (by positivity)) _
  let w (i : ℕ) := offer N i (len i) T (L i) ε
  let J := S.filter (fun i => 0 < w i)
  have sub : J ⊆ S := filter_subset _ _
  have lo : pack N len J :=
    ⟨fun i e => y.1 i (sub e), fun i e u v => y.2 i (sub e) u (sub v)⟩
  have bounds (i) (e : i ∈ J) : 1 ≤ L i ∧ L i ≤ A*N ∧ 1/L i ≤ radius len i := by
    obtain ⟨j₁,j₂,j₃⟩ := a.2.2 i (sub e)
    exact ⟨j₁,j₂,j₃ ▸ le_add_of_nonneg_right (by positivity)⟩
  have u (i) (e : i ∈ J) : w i ≤
      readout (kernel (shrink ψ (L i)) (shrink ψ T)) (spot (len i) i) := by
    obtain ⟨j₁,j₂,j₃⟩ := lo.1 i e
    exact j i _ j₁ j₂ j₃ T _ pt (pl i (sub e)) (a.2.2 i (sub e)).2.2
  have v : ∀ i ∈ J, 0 ≤ w i := fun _ e => (mem_filter.mp e).2.le
  have a₁ := arbitrary ψ hr r p lo i₀ d a.1 a.2.1 bounds v u
  refine le_trans (le_of_eq ?_) (RunTulsi.cap pt d.le m a₁)
  unfold J
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change 4/T*(max (w i) 0 ^ 2/L i) = _
  split
  next e => rw [max_eq_left e.le]
  next e => simp [max_eq_right (le_of_not_gt e)]

#print axioms arbitrary
#print axioms envelope
end LocalLegendre.RunSora
