import RunAsahidakeResult
import Conjectures.Goldbach.LocalLegendreMatchMeanProfile
noncomputable section
namespace LocalLegendre.RunSounkyo
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y r₁ r₂ c : ℝ}
open MeasureTheory

variable {A D₁ U₁ w : ℝ} {f : ℝ → ℝ}

open RunAsahidake (Grid)
open AnalyticNumberTheory.PrimeDistribution (primePi)
open AnalyticNumberTheory.SieveMethods (primeFinset mem_primeFinset_iff)

def step (n : ℕ) := Real.log n/n
def loc (n p : ℕ) := (p:ℝ)/n
def tags (n : ℕ) (x y : ℝ) := MatchMean.band (n*x) (n*y)
def F (n : ℕ) (x : ℝ) := step n*primePi (n*x)
def sample (n : ℕ) (f : ℝ → ℝ) (x y : ℝ) :=
  step n*∑p∈tags n x y,f (loc n p)

theorem stepPos (v : 1≤ n) : 0≤ step n :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast v)) (by positivity)

theorem mem (v : 1≤ n) :
    p∈tags n x y ↔ p.Prime ∧ x< loc n p ∧ loc n p≤ y := by
  have a : 0<(n:ℝ) := by exact_mod_cast v
  rw [tags,MatchMean.band_iff,loc,lt_div_iff₀ a,div_le_iff₀ a,mul_comm x,mul_comm y]

theorem card (l : x≤ y) : step n*(tags n x y).card=F n y-F n x := by
  have sub : primeFinset (n*x)⊆primeFinset (n*y) := by
    intro p t
    obtain ⟨b,c⟩ := mem_primeFinset_iff.mp t
    exact mem_primeFinset_iff.mpr ⟨b,c.trans (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _))⟩
  rw [tags,MatchMean.band,Finset.card_sdiff_of_subset sub,Nat.cast_sub (Finset.card_le_card sub),
    MatchMean.prime_card,MatchMean.prime_card,mul_sub]
  rfl

def grid (n : ℕ) (v : 1≤ n) : Grid where
  step := step n
  atPoint := loc n
  select := tags n
  F := F n
  keep := Nat.Prime
  pos := stepPos v
  mem := fun _ _ _ => mem v
  inj := by
    intro i j e
    have a : 0<(n:ℝ) := by exact_mod_cast v
    exact Nat.cast_injective (R:=ℝ) ((div_left_inj₀ a.ne').mp e)
  increments := fun _ _ l => card l

def ready (n : ℕ) (A D₁ δ : ℝ) := 1≤ n ∧ step n≤δ ∧ ∀z∈Set.Icc A D₁,|F n z-z|≤δ

theorem approximation (g : ready n A D₁ δ) (i : A≤ x) (l : x≤ y) (j : y≤D₁)
    (h : ContinuousOn f (Set.Icc x y)) (b : AntitoneOn f (Set.Icc x y))
    (m : 0≤ f y) : |sample n f x y-(∫z in x..y,f z)|≤3*δ*f x :=
  RunAsahidake.approximation (grid n g.1) l h b m g.2.1
    (fun z t => g.2.2 z (Set.Icc_subset_Icc i j t))

#print axioms stepPos
#print axioms mem
#print axioms card
#print axioms approximation
end LocalLegendre.RunSounkyo
