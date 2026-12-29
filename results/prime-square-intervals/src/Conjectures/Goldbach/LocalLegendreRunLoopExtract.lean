import Conjectures.Goldbach.LocalLegendreRunLoopScale

/-! From the critical packet to one bounded dyadic polynomial sampled at distinct integer heights. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunLoop
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

open RunFifth (Packet Critical Crowd)
open RunFifth.Pairs (height)
open RunFlex.Pairs (slack Room room)
open RunShiftGrid (phase profile sample)
variable {N : ℝ} {T M P : ℕ} {A : ℕ → ℂ} {Z : Finset ℂ} {σ : ℝ} {J : Finset ℕ}

structure Samples (N : ℝ) (P : ℕ) (J : Finset ℕ) : Prop where
  scale : Level N P
  lower : N^(592/1000:ℝ) ≤ J.card
  upper : (J.card:ℝ) ≤ 2*N^(592/1000:ℝ)
  domain : ∀ j ∈ J, (j:ℝ) ≤ height N

def Peaks (N : ℝ) :=
  ∃ (P : ℕ) (J : Finset ℕ) (a : ℕ → ℂ), Samples N P J ∧ (∀ n, ‖a n‖ ≤ 1) ∧
    ∀ j ∈ J, (P:ℝ)^(743/1000:ℝ) ≤ ‖wave P a j‖

theorem trim (s : Room N) {K : Finset ℕ}
    (b : N^(5925/10000:ℝ) < 2*slack N*J.card) (g : J.card ≤ 2*K.card) :
    ∃ D ⊆ K, N^(592/1000:ℝ) ≤ D.card ∧ (D.card:ℝ) ≤ 2*N^(592/1000:ℝ) := by
  have np := zero_lt_one.trans_le s.base
  have sp : 0 < slack N := by linarith only [s.big]
  have y : 4*slack N ≤ N^(5/10000:ℝ) := by
    apply (mul_le_mul_of_nonneg_right (by linarith only [s.big] : 4 ≤ slack N) sp.le).trans
    unfold slack
    rw [←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le s.base (by norm_num)
  have a : N^(592/1000:ℝ) ≤ K.card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*slack N)
    have e := mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ N^(592/1000:ℝ))
    rw [←Real.rpow_add np,show (5/10000:ℝ)+592/1000=5925/10000 by norm_num] at e
    apply (e.trans b.le).trans
    convert mul_le_mul_of_nonneg_left (show (J.card:ℝ) ≤ 2*K.card by exact_mod_cast g)
      (by positivity : 0 ≤ 2*slack N) using 1
    ring
  obtain ⟨D,m,h⟩ := exists_subset_card_eq (Nat.ceil_le.mpr a)
  refine ⟨D,m,?_,?_⟩ <;> rw [h]
  · exact Nat.le_ceil _
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ N^(592/1000:ℝ)),
    Real.one_le_rpow s.base (by norm_num : (0:ℝ) ≤ 592/1000)]

theorem amplify (s : Room N) (r : Critical N M σ) (m : 1 ≤ M) (a : GridData N M A J) :
    Peaks N := by
  have sp : 0 < slack N := by linarith only [s.big]
  obtain ⟨coef,low,big,h⟩ := a
  obtain ⟨b,eq,cf,start⟩ := polynomial_power A coef low 2
  let V := (((2*M:ℕ):ℝ)^(7435/10000:ℝ) / slack N^2)^2/2
  have v (j : ℕ) (i : j ∈ J) : 2*V ≤ ‖dirichletPoly b ((2*M)^2) (axis j)‖ := by
    rw [eq,norm_pow]
    unfold V
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact pow_le_pow_left₀ (by positivity) (h j i).2 _
  obtain ⟨P,U,K,l,u,d,k,g,w⟩ := half_block m start v
  have y := level s r l u
  have p := (Nat.one_le_pow 2 M m).trans l
  obtain ⟨D,e,f,z⟩ := trim s big g
  refine ⟨P,D,normalized N U b,⟨y,f,z,fun j i => (h j (k (e i))).1⟩,
    normalized_bound s r d u p cf,?_⟩
  intro j i
  rw [norm_piece d,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp]
  exact scale_large s y u (w j (e i))

theorem extract : ∀ᶠ N : ℝ in atTop, Crowd N → Peaks N := by
  filter_upwards [room,integer_samples] with N s f h
  obtain ⟨Z,T,M,σ,A,q,r,size,_⟩ := h
  obtain ⟨b,J,g⟩ := f q r size
  exact amplify s r q.length g

#print axioms trim
#print axioms amplify
#print axioms extract
end LocalLegendre.RunLoop
