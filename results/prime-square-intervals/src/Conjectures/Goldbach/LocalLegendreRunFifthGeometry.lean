import Conjectures.Goldbach.LocalLegendreRunFifthPile

/-! Necessary density, location and number of disjoint crowded cells. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

open Pairs (height cell count index step)
open Locality (pos_e census_at)
open Spectral (census)
open SplitLine (mass)
variable {N : ℝ} {Z : Finset ℂ} {T M : ℕ} {A : ℕ → ℂ} {σ : ℝ}

def occupied (N : ℝ) (Z : Finset ℂ) :=
  (range (count N)).filter fun j => (cell N Z j).Nonempty

theorem many_cells (q : Packet N Z T M σ A) (p : packed N Z)
    (h : N^(5925/10000:ℝ) < Z.card) :
    N^(1795/10000:ℝ) < (occupied N Z).card := by
  have np := zero_lt_one.trans_le q.scales.base
  have hit (z : ℂ) (i : z ∈ Z) : index N z ∈ occupied N Z := by
    obtain ⟨_,_,_,l,_,u⟩ := q.zeros z i
    have a : |z.im| ≤ height N := by rwa [abs_of_nonneg ((Nat.cast_nonneg _).trans l)]
    exact mem_filter.mpr ⟨Pairs.inside N a, z,mem_filter.mpr ⟨i,rfl⟩⟩
  have eq : ∑ j ∈ occupied N Z,((cell N Z j).card:ℝ) = Z.card := by
    have r := sum_fiberwise_of_maps_to (s:=Z) (t:=occupied N Z) hit (fun _ => (1:ℝ))
    simpa [cell] using r
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ N^(413/1000:ℝ))
  rw [←Real.rpow_add np,show (1795/10000:ℝ)+413/1000=5925/10000 by norm_num]
  apply h.trans_le
  rw [←eq,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun j i => (p j (mem_filter.mp i).2).2

theorem to_strip (q : Packet N Z T M σ A) (r : Critical N M σ) :
    Z ⊆ nontrivialZerosUpTo (height N) ∧
    (∀ z ∈ Z, 1-z.re ≤ 2565/10000) ∧
    (Z.card:ℝ) ≤ mass Z := by
  have a (z : ℂ) (i : z ∈ Z) : 0 < z.re := by linarith only [r.1,(q.zeros z i).2.1]
  refine ⟨?_,fun z i => by linarith only [r.1,(q.zeros z i).2.1],?_⟩
  · intro z i
    obtain ⟨v,_,u,l,_,j⟩ := q.zeros z i
    exact mem_nontrivialZerosUpTo.mpr ⟨v,a z i,u,by rwa [abs_of_nonneg ((Nat.cast_nonneg _).trans l)]⟩
  have e : (Z.card:ℝ) = ∑ _z ∈ Z, (1:ℝ) := by simp
  rw [e]
  apply sum_le_sum
  intro z i
  have b := (zeroMultiplicity_pos_iff (a z i) (q.zeros z i).2.2.1).mpr (q.zeros z i).1
  exact_mod_cast (show 1 ≤ zeroMultiplicity z from b)

def total (H : ℝ) := census (nontrivialZerosUpTo H) (2565/10000)

theorem total_large (h : Crowd N) : N^(5925/10000:ℝ) < total (height N) := by
  obtain ⟨Z,T,M,σ,A,q,r,b,_⟩ := h
  obtain ⟨j,l,e⟩ := to_strip q r
  exact b.trans_le (e.trans (sum_le_sum_of_subset_of_nonneg
    (fun z i => mem_filter.mpr ⟨j i,l z i⟩) (fun _ _ _ => Nat.cast_nonneg _)))

theorem high :
    ∀ᶠ N : ℝ in atTop, ∀ {T M : ℕ} {σ : ℝ} {A : ℕ → ℂ} {Z : Finset ℂ},
      Packet N Z T M σ A → Critical N M σ → N^(5925/10000:ℝ) < Z.card → N^(961/1000:ℝ) < T := by
  filter_upwards [census_at,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).eventually_ge_atTop 2]
    with N g c T M σ A Z q r s
  have n := q.scales.base
  have np := zero_lt_one.trans_le n
  by_contra! b
  have u : 2*(T:ℝ) ≤ N^(962/1000:ℝ) := by
    apply (mul_le_mul c b (Nat.cast_nonneg _) (by positivity)).trans_eq
    rw [←Real.rpow_add np]
    norm_num
  obtain ⟨_,l,e⟩ := to_strip q r
  have j : Z ⊆ nontrivialZerosUpTo (N^(962/1000:ℝ)) := by
    intro z i
    obtain ⟨v,d,y,a,k,_⟩ := q.zeros z i
    exact mem_nontrivialZerosUpTo.mpr ⟨v,by linarith [r.1],y,
      by rw [abs_of_nonneg ((Nat.cast_nonneg _).trans a)]; exact k.trans u⟩
  have t : 2 ≤ N^(962/1000:ℝ) := c.trans (Real.rpow_le_rpow_of_exponent_le n (by norm_num))
  exact (not_le.mpr s) (e.trans ((g t (by linarith [pos_e]) (by norm_num : (0:ℝ) ≤ 2565/10000) j l).trans
    (Real.rpow_le_rpow_of_exponent_le n (by unfold Locality.e; norm_num))))

#print axioms many_cells
#print axioms to_strip
#print axioms total_large
#print axioms high
end LocalLegendre.RunFifth
