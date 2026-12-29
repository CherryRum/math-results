import RunNoriGlobal
import Mathlib.NumberTheory.LSeries.WeakPNT

/-! Specialize the arbitrary packing theorem to the first N consecutive prime gaps. -/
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
variable {Y₀ : ℕ} {t : ℝ}

def nthP (i : ℕ) := Nat.nth Nat.Prime i
def following (p : ℕ) := nthP (p.primeCounting'+1)
def gap (i : ℕ) := nthP (i+1) - nthP i
def squares (N : ℕ) := ∑ i ∈ range N, gap i^2

theorem strict : StrictMono nthP := Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem next_eq (i : ℕ) : following (nthP i) = nthP (i+1) := by
  simp [following,nthP,Nat.primeCounting'_nth_eq]

theorem packed (N : ℕ) : intervals (nthP N) following ((range N).image nthP) := by
  refine ⟨?_,?_,?_⟩
  · intro i k
    obtain ⟨j,r,rfl⟩ := mem_image.mp k
    rw [next_eq]
    exact ⟨(Nat.prime_nth_prime _).pos,strict (Nat.lt_succ_self _),strict.monotone (mem_range.mp r)⟩
  · intro i k j l t
    obtain ⟨n,_,rfl⟩ := mem_image.mp k
    obtain ⟨m,_,rfl⟩ := mem_image.mp l
    rw [next_eq]
    exact strict.monotone (strict.lt_iff_lt.mp t)
  intro i k n v w p
  obtain ⟨j,_,rfl⟩ := mem_image.mp k
  rw [next_eq] at w
  exact v.not_ge (Nat.le_nth_of_lt_nth_succ w p)

theorem prime_sum (N : ℕ) :
    (squares N:ℝ) = ∑ i ∈ (range N).image nthP, sqLen i (following i) := by
  rw [sum_image strict.injective.injOn,squares,Nat.cast_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sqLen,next_eq,gap,Nat.cast_pow,Nat.cast_sub (strict (Nat.lt_succ_self i)).le]

theorem prime_bound (hr : RealWeil) (r : 7/12 < B) :
    ∀ᶠ N : ℕ in atTop, (squares N:ℝ) < B*nthP N*(log (nthP N))^3 := by
  filter_upwards [strict.tendsto_atTop.eventually (global_bound hr r)] with N h
  rw [prime_sum]
  exact h _ _ (packed N)

#print axioms strict
#print axioms next_eq
#print axioms packed
#print axioms prime_sum
#print axioms prime_bound
end LocalLegendre.RunNori
