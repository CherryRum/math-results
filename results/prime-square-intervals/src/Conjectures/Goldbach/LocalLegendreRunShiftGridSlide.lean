import Conjectures.Goldbach.LocalLegendreRunShiftGridProducts
import Conjectures.Goldbach.LocalLegendreRunShiftGridTransport

/-! Localize the fourth moment by sums over short sliding intervals of integer products. -/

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

variable {l r D P L : ℕ} {δ : ℝ}

theorem drag_le {m n : ℕ} (p : 1 ≤ m) (e : m ≤ n) (s : (L:ℝ)*((n-m:ℕ):ℝ) ≤ δ * (m:ℝ)) :
    ‖drag m n L‖ ≤ δ := by
  have a : (0:ℝ) < m := by exact_mod_cast p
  have b : (m:ℝ) ≤ n := by exact_mod_cast e
  have h := a.trans_le b
  have z := sub_nonneg.mpr (Real.log_le_log a b)
  rw [drag,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [←Real.log_div h.ne' a.ne']
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h a)) (Nat.cast_nonneg L)).trans
  rw [show (n:ℝ)/m - 1 = ((n:ℝ)-m)/m by rw [sub_div,div_self a.ne'],←mul_div_assoc,div_le_iff₀ a]
  simpa only [Nat.cast_sub e] using s

theorem phase_norm {n : ℕ} (p : 1 ≤ n) (u : ℝ) : ‖phase u n‖ = 1 := by
  rw [phase, Complex.norm_natCast_cpow_of_pos p]
  simp

def sliding (l r D P : ℕ) (u δ : ℝ) :=
  energy (items l r D) place (fun k => phase u (size k)) P δ

theorem slide {u W : ℝ} (x : 1 ≤ l) (a : 1 ≤ P) (b : r*r+D ≤ P)
    (z : 0 ≤ δ) (v : δ ≤ 1/2) (j : ((⌊W⌋₊+1:ℕ):ℝ)*D ≤ δ * ((l*l:ℕ):ℝ)) :
    (D:ℝ)^2 * fourth u W l r ≤ 1296 * tax (⌊W⌋₊+1) P * sliding l r D P u δ := by
  rw [copied x]
  apply move_mean _ _ _ _ (Nat.succ_pos _) a _ z v
  · intro k i
    obtain ⟨p,m,_,h⟩ := item_facts x i
    apply drag_le p (Nat.le_add_right ..)
    rw [Nat.add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) (by positivity)).trans
      (j.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr m) z))
  · exact fun k i => (phase_norm (item_facts x i).1 u).le
  · intro k i
    obtain ⟨p,_,m,h⟩ := item_facts x i
    exact ⟨p,mem_Icc.mpr ⟨p.trans (Nat.le_add_right ..),(Nat.add_le_add m h.le).trans b⟩⟩

#print axioms drag_le
#print axioms phase_norm
#print axioms slide
end LocalLegendre.RunShiftGrid
