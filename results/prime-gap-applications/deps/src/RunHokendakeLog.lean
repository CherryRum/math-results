import RunHiziridakeResult
noncomputable section
namespace LocalLegendre.RunHokendake
open Finset Filter Real MeasureTheory
open PrimeGaps (RealWeil)
open scoped ContDiff ComplexConjugate Real ArithmeticFunction
open RunNami
open PrimeGaps.Wings (wt wt_nonneg)
open RunClove RunThyme
open RunTulsi (kernel)
variable {J K U V s : ℕ} {Y α u v : ℝ} {S : Finset ℕ} {x : ℕ → ℝ}
open scoped Classical Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
variable {N n m p q r M D d a b i j k : ℕ} {P Q T : Finset ℕ} {X H L C δ κ ρ θ : ℝ}


variable {R A B : ℕ → ℕ}
open RunKitadake (Around)

open RunAinodake (Size fit bounds Place Spaced rad scale step)
open RunTulsi (shrink swap)

variable {w : ℕ}

open RunShiomidake (Panel)

open RunArakawadake (rest residual)

open RunWarusawa (variance dev)

open RunHiziridake (Family moment rangeRow)


def diff (J K : ℕ) := ((candidates J K).card:ℝ)-((K:ℝ)-J)/log J

theorem logs (j : 4≤ r) (k : J.sqrt=r) :
    2≤2*log r ∧ 2*log r≤ log J ∧ log J≤2*log r+2/r := by
  obtain ⟨s,t⟩ := Nat.eq_sqrt'.mp k.symm
  have p : 0< r := by omega
  have a : (r:ℝ)^2≤J := by exact_mod_cast s
  have b : (J:ℝ)≤((r+1:ℕ):ℝ)^2 := by exact_mod_cast t.le
  have z : 0<(r:ℝ)^2 := by positivity
  have x := log_le_log z a
  have y := log_le_log (z.trans_le a) b
  rw [log_pow,Nat.cast_ofNat] at x y
  exact ⟨by linarith only [(tall j).1],x,by rw [show 2/(r:ℝ)=2*(1/r) by ring];linarith only [log_next p,y]⟩

theorem move (j : 4≤ r) (k : J.sqrt=r) (i : J≤K) (h : K≤J+r) :
    0≤ diff J K-dev r J K ∧ diff J K-dev r J K≤1 := by
  obtain ⟨a,b,c⟩ := logs j k
  have p : (0:ℝ)< r := by exact_mod_cast (show 0< r by omega)
  have z : 0<2*log r := by linarith only [a]
  have e := z.trans_le b
  have l : 0≤(K:ℝ)-J := by exact sub_nonneg.mpr (Nat.cast_le.mpr i)
  have u : (K:ℝ)-J≤ r := by linarith only [show (K:ℝ)≤J+(r:ℝ) by exact_mod_cast h]
  have m : ((K:ℝ)-J)*(log J-2*log r)≤2 :=
    (mul_le_mul u (by linarith only [c] : log J-2*log r≤2/(r:ℝ))
      (sub_nonneg.mpr b) p.le).trans_eq (mul_div_cancel₀ _ p.ne')
  rw [diff,dev,sub_sub_sub_cancel_left,div_sub_div _ _ z.ne' e.ne']
  refine ⟨div_nonneg (by rw [mul_comm (2*log r),←mul_sub];exact mul_nonneg l (sub_nonneg.mpr b))
    (mul_pos z e).le,(div_le_iff₀ (mul_pos z e)).mpr ?_⟩
  linarith only [m,mul_le_mul a (a.trans b) (by norm_num : (0:ℝ)≤2) z.le]

#print axioms logs
#print axioms move
end LocalLegendre.RunHokendake
