import Conjectures.Goldbach.LocalLegendreAmplifyWave
import Conjectures.Goldbach.LocalLegendreRunFifthEnergy

/-! Sum by real part and bound the Gaussian mean over a window of length 3 N^(-0.800). -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

section
open LocalLegendre.Spectral (swallow)
open LocalLegendre.SplitLine (mass)
open LocalLegendre.Locality (pos_e small_e pay price census_at)
open LocalLegendre.RunFifth.Pairs (cell count index step weight squareMass height)
variable {N T d : ℝ} {S Z : Finset ℂ}

def profile (N : ℝ) (z : ℂ) := ‖Spectral.coeff (N^2) z‖

theorem tilt (n : 1 ≤ N) (z : ℂ) (i : d-Locality.e ≤ 1-z.re) :
    profile N z ≤ N^(-2*(d-Locality.e))*mult z := by
  have np := zero_lt_one.trans_le n
  rw [profile,Spectral.coeff_norm (by positivity),←Real.rpow_natCast_mul np.le,mul_comm _ (mult z)]
  apply mul_le_mul_of_nonneg_left _ (mult_nn z)
  exact Real.rpow_le_rpow_of_exponent_le n (by push_cast; linarith only [i])

theorem tilt_bill (n : 1 ≤ N) (s : ∀ z ∈ S,d-Locality.e ≤ 1-z.re) :
    squareMass N S (profile N) ≤ N^(-4*(d-Locality.e))*bill N S := by
  have np := zero_lt_one.trans_le n
  have eq : N^(-4*(d-Locality.e))=(N^(-2*(d-Locality.e)))^2 := by
    rw [←Real.rpow_mul_natCast np.le]
    congr 1
    push_cast
    ring
  rw [eq,bill,squareMass,squareMass,mul_sum]
  apply sum_le_sum
  intro j _
  rw [←mul_pow]
  apply pow_le_pow_left₀ (RunFifth.Pairs.weight_nn (fun _ _ => norm_nonneg _) _ _)
  unfold weight
  rw [mul_sum]
  exact sum_le_sum fun z i => tilt n z (s z (mem_filter.mp i).1)

theorem layer :
    ∀ᶠ N : ℝ in atTop, Thin N → ∀ {d : ℝ} {S : Finset ℂ}, d ∈ Set.Icc (16/100:ℝ) 1 →
      zone N d S → (∀ z ∈ S,d-Locality.e ≤ 1-z.re) →
      squareMass N S (profile N) ≤ N^(-(2/10000:ℝ)) := by
  filter_upwards [signed_bill,eventually_ge_atTop (1:ℝ)] with N h n thin d S e q s
  have np := zero_lt_one.trans_le n
  apply ((tilt_bill n s).trans (mul_le_mul_of_nonneg_left (h thin e q) (by positivity))).trans
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le n (by unfold Locality.e; linarith only [e.1])

#print axioms tilt
#print axioms tilt_bill
#print axioms layer
end

section
open LocalLegendre.Spectral (swallow)
open LocalLegendre.SplitLine (mass)
open LocalLegendre.Locality (pos_e small_e pay price census_at)
open LocalLegendre.RunFifth.Pairs (cell count index step weight squareMass height)
variable {N T d : ℝ} {S Z : Finset ℂ}

def top (j : ℕ) : ℝ := ((j:ℝ)+1)/100000

def layers (N : ℝ) (j : ℕ) :=
  (central N Locality.e).filter fun z => top j-Locality.e ≤ 1-z.re ∧ 1-z.re ≤ top j

theorem mesh_cover (z : ℂ) (i : z ∈ central N Locality.e) :
    ∃ j ∈ range 100000,z ∈ layers N j := by
  obtain ⟨_,a,b,_⟩ := mem_nontrivialZerosUpTo.mp (mem_filter.mp i).1
  let j := ⌊100000*(1-z.re)⌋₊
  have u : (j:ℝ) ≤ 100000*(1-z.re) := Nat.floor_le (by linarith only [b])
  have l : 100000*(1-z.re) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have r : j < 100000 := by
    have h : (j:ℝ) < 100000 := by linarith only [a,u]
    exact_mod_cast h
  refine ⟨j,mem_range.mpr r,mem_filter.mpr ⟨i,?_⟩⟩
  unfold top Locality.e
  constructor <;> linarith only [l,u]

theorem mesh :
    ∀ᶠ N : ℝ in atTop, Thin N → squareMass N (central N Locality.e) (profile N) ≤
      (100000:ℝ)^2 * N^(-(2/10000:ℝ)) := by
  filter_upwards [layer,eventually_ge_atTop (1:ℝ)] with N h n thin
  have np := zero_lt_one.trans_le n
  have sub (j : ℕ) (_ : j ∈ range 100000) : layers N j ⊆ central N Locality.e := filter_subset ..
  have ctl (j : ℕ) (i : j ∈ range 100000) :
      squareMass N (layers N j) (profile N) ≤ N^(-(2/10000:ℝ)) := by
    rcases (layers N j).eq_empty_or_nonempty with e|e
    · rw [e];simp [squareMass,weight,cell];positivity
    obtain ⟨z,l⟩ := e
    have a := lt_of_not_ge (mem_filter.mp (sub j i l)).2
    have b := (mem_filter.mp l).2.2
    have r : (j:ℝ)+1 ≤ 100000 := by
      exact_mod_cast (show j+1 ≤ 100000 from mem_range.mp i)
    have u : top j ∈ Set.Icc (16/100:ℝ) 1 := by
      unfold Amplify.edge Locality.e at a
      exact ⟨by linarith only [a,b],by unfold top; linarith only [r]⟩
    exact h thin u ⟨fun _ m => (mem_filter.mp (sub j i m)).1,
      fun _ m => (mem_filter.mp m).2.2⟩ (fun _ m => (mem_filter.mp m).2.1)
  have q := energy_cover (fun _ _ => norm_nonneg _) sub (fun z i => mesh_cover z i) ctl
  rw [card_range] at q
  push_cast at q
  exact q

#print axioms mesh_cover
#print axioms mesh
end

section
open LocalLegendre.Spectral (swallow)
open LocalLegendre.SplitLine (mass)
open LocalLegendre.Locality (pos_e small_e pay price census_at)
open LocalLegendre.RunFifth.Pairs (cell count index step weight squareMass height)
variable {N T d : ℝ} {S Z : Finset ℂ}

open Locality (gaussian kernel)
open Spectral (coeff)

theorem span_one {N : ℝ} (n : 1 ≤ N) : 1 ≤ RunFifth.Pairs.width N :=
  Real.one_le_rpow n (by norm_num : (0:ℝ) ≤ 800/1000)

theorem gram :
    ∀ᶠ N : ℝ in atTop, Thin N →
      (∑ z ∈ central N Locality.e, ∑ w ∈ central N Locality.e,
        ‖coeff (N^2) z‖ * ‖coeff (N^2) w‖ * kernel (RunFifth.Pairs.width N) z w) ≤
        (16*100000^2)*N^(-(2/10000:ℝ)) := by
  filter_upwards [mesh,eventually_gt_atTop (1:ℝ)] with N g n thin
  have h (z : ℂ) (i : z ∈ central N Locality.e) : |z.im| ≤ height N :=
    (mem_nontrivialZerosUpTo.mp (mem_filter.mp i).1).2.2.2
  apply (RunFifth.Pairs.gram_le n.le (f:=profile N) (fun _ _ => norm_nonneg _) h).trans
  exact (mul_le_mul_of_nonneg_left (g thin) (by norm_num : (0:ℝ) ≤ 16)).trans_eq (mul_assoc ..).symm

theorem local_energy :
    ∀ᶠ N : ℝ in atTop, Thin N →
      (∫ t in (0:ℝ)..(3/RunFifth.Pairs.width N), ‖mainWave N Locality.e t‖^2) ≤ N^(-(80015/100000:ℝ)) := by
  obtain ⟨C,c,h⟩ := gaussian
  filter_upwards [gram,swallow 0 (by positivity : 0 < C*(16*100000^2)) (by norm_num : (0:ℝ) < 1/20000),
    eventually_gt_atTop (1:ℝ)] with N g b n thin
  have np : 0 < N := by linarith
  have a := h (span_one n.le) (central N Locality.e) (coeff (N^2)) (fun _ hz => by
    obtain ⟨_,x,y,_⟩ := mem_nontrivialZerosUpTo.mp (mem_filter.mp hz).1
    exact ⟨x,y⟩)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (span_one n.le))
  apply (a.trans (mul_le_mul_of_nonneg_left (g thin) c.le)).trans
  rw [←mul_assoc]
  rw [pow_zero,mul_one] at b
  apply (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ N^(-(2/10000:ℝ)))).trans_eq
  unfold RunFifth.Pairs.width
  rw [←Real.rpow_add np,←Real.rpow_add np]
  norm_num

#print axioms span_one
#print axioms gram
#print axioms local_energy
end

end LocalLegendre.RunFifth
