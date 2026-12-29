import RunSoraResolution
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

def poor (α : ℝ) (r H : ℕ) :=
  (primes r H).card * log r ≤ (1-8*α)*H*r

theorem fraction (a : 0 < α) (g : α ≤ 1/8) :
    (1+α)^4*(1-8*α) ≤ 1-3*α := by
  have h : (1+α)^4 ≤ 1+5*α := by
    have u : α^2 ≤ α/8 := by nlinarith only [a,g]
    have v := mul_le_mul_of_nonneg_left u a.le
    have w := mul_le_mul_of_nonneg_left v a.le
    linarith only [u,v,w,a]
  linarith only [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1-8*α),sq_nonneg α]

theorem amplify {x y z f i h : ℝ} (a : 0 < α) (g : α ≤ 1/8) (p : 0 < i)
    (q : 0 < h) (u : 0 ≤ f) (e : 0 ≤ z) (j : z ≤ (1+α)*y)
    (m : f*y ≤ (1-8*α)*h*i) (w : x ≤ (1+α)^2*i/h) :
    2*α*i ≤ (1-α)*i-(1+α)/2*x*(f*(2*z/i)) := by
  have k := (mul_le_mul_of_nonneg_left j u).trans (show f*((1+α)*y) ≤
      (1+α)*((1-8*α)*h*i) by linarith only [mul_le_mul_of_nonneg_left m (by positivity :
        0 ≤ 1+α)])
  have t := mul_le_mul w k (mul_nonneg u e) (by positivity)
  have l : x*(f*z) ≤ (1+α)^3*(1-8*α)*i^2 := by
    refine t.trans_eq ?_
    field_simp
  rw [le_sub_comm,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ p]
  linarith only [mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 1+α),
    mul_le_mul_of_nonneg_right (fraction a g) (sq_nonneg i)]

theorem adapted (a : 0 < α) (g : α ≤ 1/8) (p : 0 < N) (u : 0 < H)
    (d : (H:ℝ) ≤ α*N) (l : N ≤ r) (z : r+H ≤ 2*N) :
    zoom N H α r ≤ (1+α)^2*r/H ∧ zoom N H α r ≤ 2*(r:ℝ)/H := by
  have y : (N:ℝ) ≤ r := by exact_mod_cast l
  have k := (fine a g p u l z).2.1
  have f : ((r+H:ℕ):ℝ) ≤ (1+α)*r := by
    push_cast
    linarith only [d,mul_le_mul_of_nonneg_left y a.le]
  have b : zoom N H α r ≤ (1+α)^2*r/H := by
    refine k.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith only [mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 1+α)]
  exact ⟨b,b.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by nlinarith only [a,g]) (by positivity)) (by positivity))⟩

theorem loss (a : 0 < α) (g : α ≤ 1/8) (p : 0 < N) (u : 0 < H)
    (d : (H:ℝ) ≤ α*N) (l : N ≤ r) (z : r+H ≤ 2*N) (m : poor α r H)
    (j : log (2*N:ℕ) ≤ (1+α)*log r) :
    2*α*r ≤ offer N r H (ref N H α) (zoom N H α r) α :=
  amplify a g (Nat.cast_pos.mpr (p.trans_le l)) (by positivity) (by positivity)
    (log_natCast_nonneg _) j m ((min_le_right _ _).trans (adapted a g p u d l z).1)

#print axioms fraction
#print axioms amplify
#print axioms adapted
#print axioms loss
end LocalLegendre.RunSora
