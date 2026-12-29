import RunSoraScale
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

def ref (N H : ℕ) (α : ℝ) := (4/α)*(N:ℝ)/H
def zoom (N H : ℕ) (α : ℝ) (r : ℕ) :=
  ((H:ℝ)/(r+H:ℕ) - 1/ref N H α)⁻¹

theorem fine (a : 0 < α) (g : α ≤ 1/8)
    (p : 0 < N) (u : 0 < H) (_l : N ≤ r) (z : r+H ≤ 2*N) :
    1 ≤ zoom N H α r ∧ zoom N H α r ≤ (1+α)*(r+H:ℕ)/H ∧
    1/zoom N H α r+1/ref N H α = (H:ℝ)/(r+H:ℕ) := by
  have y : (0:ℝ) < N := by positivity
  have q : (0:ℝ) < H := by positivity
  have b : 0 < ((r+H:ℕ):ℝ) := by positivity
  have k : ((r+H:ℕ):ℝ) ≤ 2*N := by exact_mod_cast z
  have t : 0 < ref N H α := by unfold ref;positivity
  have j : 1/((1+α)*(r+H:ℕ)/H) ≤ (H:ℝ)/(r+H:ℕ) - 1/ref N H α := by
    have f : (1+α)*((r+H:ℕ):ℝ) ≤ 4*N := by
      linarith only [k,mul_le_mul_of_nonneg_right g b.le,y]
    unfold ref
    field_simp
    nlinarith only [f,mul_le_mul_of_nonneg_left f a.le,a,y]
  have m : 0 < (H:ℝ)/(r+H:ℕ) - 1/ref N H α := lt_of_lt_of_le (by positivity) j
  have f : (H:ℝ)/(r+H:ℕ) ≤ 1 :=
    (div_le_one b).mpr (by exact_mod_cast Nat.le_add_left H r)
  unfold zoom
  refine ⟨?_,?_,?_⟩
  · rw [← one_div,le_div_iff₀ m,one_mul]
    exact (sub_le_self _ (by positivity)).trans f
  · rw [← one_div,div_le_iff₀ m,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp j
  rw [one_div,inv_inv,sub_add_cancel]

theorem scale_fit (a : 0 < α) (g : α ≤ 1/8)
    (p : 0 < N) (u : 0 < H) (h : H ≤ N)
    (y : pack N (fun _ => H) S) :
    scales (4/α) N S (fun _ => H) (ref N H α) (zoom N H α) := by
  have n : (0:ℝ) < N := by positivity
  have q : (0:ℝ) < H := by positivity
  have j : (1:ℝ) ≤ H := by exact_mod_cast u
  have t : 4 ≤ 4/α := by rw [le_div_iff₀ a];linarith
  refine ⟨?_,?_,?_⟩
  · rw [ref,le_div_iff₀ q]
    linarith only [n,(Nat.cast_le (α:=ℝ)).mpr h,mul_le_mul_of_nonneg_right t n.le]
  · rw [ref,div_le_iff₀ q]
    exact le_mul_of_one_le_right (by positivity) j
  intro r m
  obtain ⟨l,_,w⟩ := y.1 r m
  obtain ⟨k,e,f⟩ := fine a g p u l w
  refine ⟨k,e.trans ?_,f⟩
  refine (div_le_self (by positivity) j).trans ?_
  have z : ((r+H:ℕ):ℝ) ≤ 2*N := by exact_mod_cast w
  linarith only [mul_le_mul_of_nonneg_left z (show 0 ≤ 1+α by positivity),
    mul_le_mul_of_nonneg_right t n.le,mul_le_mul_of_nonneg_right g n.le,n]

#print axioms fine
#print axioms scale_fit
end LocalLegendre.RunSora
