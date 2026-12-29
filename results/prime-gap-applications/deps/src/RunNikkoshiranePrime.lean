import RunNishiazumaResult
import RunNantaisanResult
noncomputable section
namespace LocalLegendre.RunNikkoshirane
open Finset Filter Real
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {N n m p q r M D J U V K u t d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C α δ κ ρ θ Y : ℝ} {B : Set ℕ}

variable {x y z r A B₁ : ℝ} {f : ℝ → ℝ}
open MeasureTheory


variable {h F w E : ℕ} {ε η M₁ P₁ Q₁ : ℝ} {S : Finset ℕ}

open RunYakushidake (Fits band count scale first second length)

open RunTakaozan (pad sumPairs)


open RunTakaozan (pool cross)
variable {m₁ : ℕ}

open RunNantaisan (composites central unit total amount)
open RunNishiazuma (Range)


def low (n F a b : ℕ) := (composites a b).filter (fun m => m.minFac≤ n/F)
def high (n a b : ℕ) := (composites a b).filter (fun m => n< m.minFac)

theorem endBound (g : Range n w a b) (v : 4≤ w) : b≤ n^2+2*n*w ∧ b≤2*n^2 := by
  have l : b≤ n^2+2*n*w := by linarith only [g.stop,g.high,Nat.mul_le_mul_left n v]
  exact ⟨l,by linarith only [l,Nat.mul_le_mul_left n (RunNishiazuma.ample g v).2.1,
    Nat.zero_le (n*w)]⟩

theorem factor (k : m∈composites a b) :
    1< m ∧ m.minFac.Prime ∧ m.minFac*(m/m.minFac)=m ∧ m.minFac≤ m/m.minFac := by
  obtain ⟨_,i,j⟩ := mem_filter.mp k
  exact ⟨j,Nat.minFac_prime j.ne',Nat.mul_div_cancel' (Nat.minFac_dvd _),
    Nat.minFac_le_div (zero_lt_one.trans j) i⟩

theorem companion (k : m∈composites a b) (c : m< m.minFac^3) : (m/m.minFac).Prime := by
  obtain ⟨_,i,t,j⟩ := factor k
  have r := Nat.minFac_prime (show m/m.minFac≠1 by have := i.two_le;omega)
  have u := Nat.minFac_le_of_dvd r.two_le (dvd_trans (Nat.minFac_dvd _)
    (show m/m.minFac∣m from ⟨m.minFac,by rw [mul_comm,t]⟩))
  by_contra l
  have y := (Nat.pow_le_pow_left u 2).trans (Nat.minFac_sq_le_self (by have := i.two_le;omega) l)
  have x := Nat.mul_le_mul_left m.minFac y
  rw [t] at x
  nlinarith only [x,c]

theorem cover (g : Range n w a b) (v : 4≤ w) (p : 0<F) (z : 2*F^3≤ n) :
    composites a b⊆central n F a b∪low n F a b∪high n a b := by
  intro m k
  by_cases i : n< m.minFac
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨k,i⟩))
  apply mem_union.mpr
  left
  by_cases j : m.minFac≤ n/F
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨k,j⟩))
  have l := (Nat.div_lt_iff_lt_mul p).mp (lt_of_not_ge j)
  have u := (mem_Ioc.mp (mem_filter.mp k).1).2.trans (endBound g v).2
  have h : m< m.minFac^3 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (F^3))
    have r : n^3<(m.minFac*F)^3 := by gcongr
    linarith only [r,Nat.mul_le_mul_right (F^3) u,Nat.mul_le_mul_right (n^2) z]
  exact mem_union.mpr (.inl (mem_filter.mpr ⟨k,mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨lt_of_not_ge j,le_of_not_gt i⟩,(factor k).2.1⟩,companion k h⟩))

#print axioms endBound
#print axioms factor
#print axioms companion
#print axioms cover
end LocalLegendre.RunNikkoshirane
