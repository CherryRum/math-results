import Conjectures.Goldbach.LocalLegendreRunTandemTwist
import Conjectures.Goldbach.LocalLegendreRunTandemRectangle

/-! Weighted simultaneous sampling with a different origin for every cell. The sample points may have different real parts. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunTandem
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}

open Complex (I)

structure Boxes (Y : ℕ → Finset ℂ) (R H : ℕ) (σ K : ℝ) : Prop where
  nn : 0 ≤ K
  re : ∀ j ∈ range R, ∀ z ∈ Y j, z.re ∈ Set.Icc σ (σ+1)
  im : ∀ j ∈ range R, ∀ z ∈ Y j, edge H j ≤ z.im ∧ z.im < edge H (j+1)
  cap : ∀ j ∈ range R, ∀ v : ℝ, (((Y j).filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ K

def amount (Y : ℕ → Finset ℂ) (A : ℕ → ℂ) (P j : ℕ) : ℝ :=
  ∑ z ∈ Y j, ‖dirichletPoly A P z‖^2

theorem family (h : Boxes Y R H σ K) (w : ℕ → ℝ) (wp : ∀ j, 0 ≤ w j)
    (b : ∀ u ∈ Set.Icc σ (σ+1), ∀ k ≤ 2,
      ∑ j ∈ range R, w j * slice H (level A P k u) j ≤ B) :
    ∑ j ∈ range R, w j * amount Y A P j ≤ 9*K*B := by
  let f (j : ℕ) (z : ℂ) := z - edge H j*I
  let a (j : ℕ) := twist A (w j) (edge H j)
  let U (j : ℕ) := (Y j).image (f j)
  have im (j : ℕ) (z : ℂ) : (f j z).im = z.im-edge H j := by simp [f]
  have r (j : ℕ) (e : j ∈ range R) (y : ℂ) (hy : y ∈ U j) : y.re ∈ Set.Icc σ (σ+1) := by
    obtain ⟨z,i,rfl⟩ := mem_image.mp hy
    simpa [f] using h.re j e z i
  have t (j : ℕ) (e : j ∈ range R) (y : ℂ) (hy : y ∈ U j) : 0 ≤ y.im ∧ y.im < H := by
    obtain ⟨z,i,rfl⟩ := mem_image.mp hy
    obtain ⟨l,v⟩ := h.im j e z i
    rw [edge_step] at v
    rw [im]
    exact ⟨sub_nonneg.mpr l,by linarith only [v]⟩
  have c (j : ℕ) (e : j ∈ range R) (k : ℕ) (_ : k < H) :
      (((U j).filter (fun z => ⌊z.im⌋₊=k)).card:ℝ) ≤ K := by
    apply le_trans _ (h.cap j e (edge H j + k))
    apply Nat.cast_le.mpr
    apply le_trans _ (card_image_le (f:=f j))
    apply card_le_card
    intro y v
    obtain ⟨q,l⟩ := mem_filter.mp v
    have d := (Nat.floor_eq_iff (t j e y q).1).mp l
    obtain ⟨z,i,rfl⟩ := mem_image.mp q
    rw [im] at d
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨i,by constructor <;> linarith only [d.1,d.2]⟩,rfl⟩
  have mean (u : ℝ) (hu : u ∈ Set.Icc σ (σ+1)) (k : ℕ) (hk : k ≤ 2) :
      ∑ j ∈ range R,(∫ x in (0:ℝ)..H,level (a j) P k u x) ≤ B := by
    apply le_trans _ (b u hu k hk)
    apply le_of_eq
    apply sum_congr rfl
    intro j _
    rw [slice,edge_step]
    exact twist_integral A (wp j) _ _ _ _ _
  apply le_trans _ (dirichletPoly_family_sampling_strip (range R) a U h.nn r t c mean)
  apply le_of_eq
  apply sum_congr rfl
  intro j _
  have inj : Function.Injective (f j) := fun _ _ e => sub_left_inj.mp e
  rw [show U j=(Y j).image (f j) by rfl,sum_image inj.injOn,amount,mul_sum]
  apply sum_congr rfl
  intro z _
  unfold a f
  rw [twist_norm _ (wp j),sub_add_cancel]

#print axioms family
end LocalLegendre.RunTandem
