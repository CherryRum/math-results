import Conjectures.Goldbach.LocalLegendreRunShiftGridTransfer
import AnalyticNumberTheory.PrimeDistribution.InghamDetectorPolynomial
import AnalyticNumberTheory.PrimeDistribution.InghamTypeI

/-! The actual coefficient of the zero detector has a decreasing multiplier on an exact interval. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunShiftGrid
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def first (X i : ℕ) := max (X+1) (2^i)
def last (Y : ℝ) (i : ℕ) := min ⌊Y⌋₊ (2*2^i-1)
def edge (i : ℕ) := 2*2^i
def coeff (X : ℕ) (Y : ℝ) (i : ℕ) :=
  Ingham.blockCoeff (inghamRieszCoeff X Y) X ⌊Y⌋₊ i
def mask (Y : ℝ) (i : ℕ) (A : Finset ℕ) (n : ℕ) :=
  profile (edge i) A n * inghamRieszWeight 6 Y n

variable {X i m n : ℕ} {Y : ℝ} {A : Finset ℕ}

theorem interval :
    n ∈ Icc (first X i) (last Y i) ↔ X < n ∧ n ≤ ⌊Y⌋₊ ∧ Nat.log 2 n = i := by
  simp only [mem_Icc,first,last, max_le_iff,le_min_iff]
  have h : 0 < 2*2^i := by positivity
  constructor
  · rintro ⟨⟨a,b⟩,c,e⟩
    exact ⟨by omega,c,Nat.log_eq_of_pow_le_of_lt_pow b (by rw [pow_succ'];omega)⟩
  · rintro ⟨a,b,c⟩
    have j := (Nat.log_eq_iff (Or.inr ⟨by decide,by omega⟩)).mp c
    rw [pow_succ'] at j
    omega

theorem support (q : n ∈ Icc (first X i) (last Y i)) :
    1 ≤ n ∧ 2^i ≤ n ∧ n ≤ edge i ∧ (n:ℝ) ≤ Y := by
  have v := interval.mp q
  have w := (Nat.log_eq_iff (Or.inr ⟨by decide,by omega⟩)).mp v.2.2
  rw [pow_succ'] at w
  have p : 0 < ⌊Y⌋₊ := by omega
  exact ⟨by omega,w.1,w.2.le,
    (Nat.le_floor_iff (Nat.floor_pos.mp p |> zero_le_one.trans)).mp v.2.1⟩

theorem masks (q : n ∈ Icc (first X i) (last Y i)) (A : Finset ℕ) :
    0 ≤ mask Y i A n ∧ mask Y i A n ≤ 4 := by
  obtain ⟨p,f,t,w⟩ := support q
  have y : 0 < Y := lt_of_lt_of_le (by exact_mod_cast p : (0:ℝ)< n) w
  have k := profile_range (Nat.one_le_pow _ _ (by decide)) f t (le_refl _) A
  have h := sub_nonneg.mpr ((div_le_one y).mpr w)
  have l : 1-(n:ℝ)/Y ≤ 1 := sub_le_self _ (by positivity)
  exact ⟨mul_nonneg k.1 (pow_nonneg h _),
    (mul_le_of_le_one_right k.1 (pow_le_one₀ h l)).trans k.2⟩

theorem monotone (a : m ∈ Icc (first X i) (last Y i)) (b : n ∈ Icc (first X i) (last Y i))
    (o : m ≤ n) (A : Finset ℕ) : mask Y i A n ≤ mask Y i A m := by
  obtain ⟨p,f,t,w⟩ := support b
  have y : 0 < Y := lt_of_lt_of_le (by exact_mod_cast p : (0:ℝ)< n) w
  have h := sub_nonneg.mpr ((div_le_one y).mpr w)
  obtain ⟨z,g,u,_⟩ := support a
  have v := profile_range (Nat.one_le_pow _ _ (by decide)) g u (le_refl _) A
  exact mul_le_mul (profile_decreases z o t A)
    (pow_le_pow_left₀ h (sub_le_sub_left (div_le_div_of_nonneg_right
      (by exact_mod_cast o : (m:ℝ) ≤ n) y.le) _) 6) (pow_nonneg h _) v.1

theorem sample_riesz (X : ℕ) (Y : ℝ) (i : ℕ) (A : Finset ℕ) (t : ℝ) :
    sample (edge i) (coeff X Y i) A t =
      ∑ n ∈ Icc (first X i) (last Y i),
        (mask Y i A n:ℂ)*(inghamDetectorCoeff X n * phase t n) := by
  have f : Icc (first X i) (last Y i) ⊆ Icc 1 (edge i) :=
    fun n r => mem_Icc.mpr ⟨(support r).1,(support r).2.2.1⟩
  unfold sample
  rw [←sum_subset f (by
    intro n _ r
    rw [coeff, Ingham.blockCoeff, ite_eq_right (mt interval.mpr r), mul_zero,zero_mul])]
  apply sum_congr rfl
  intro n r
  have b := interval.mp r
  rw [coeff,Ingham.blockCoeff,ite_eq_left b,inghamRieszCoeff,ite_eq_left b.2.1,mask,Complex.ofReal_mul]
  ring

#print axioms interval
#print axioms support
#print axioms masks
#print axioms monotone
#print axioms sample_riesz
end LocalLegendre.RunShiftGrid
