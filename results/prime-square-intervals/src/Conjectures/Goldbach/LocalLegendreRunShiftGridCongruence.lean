import Conjectures.Goldbach.LocalLegendreRunQuarterPower
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompleteWeil

/-! Fourier expansion of the modular hyperbola with its first coordinate restricted to units. -/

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

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]

def point (h : ℤ) (x y : ZMod q) : ℂ :=
  if IsUnit x ∧ x*y = (h:ZMod q) then 1 else 0

theorem orthogonal (h : ℤ) (x y : ZMod q) :
    (q:ℂ)*point h x y = ∑ k : ZMod q, ZMod.stdAddChar (k*y) *
      reciprocalPhase q (-(k.val:ℤ)*h) x := by
  by_cases g : IsUnit x
  · have e : y - (h:ZMod q)*x⁻¹ = 0 ↔ x*y = (h:ZMod q) := by
      rw [sub_eq_zero, ← g.mul_right_inj (b := y),mul_left_comm x,ZMod.mul_inv_of_unit _ g,mul_one]
    calc
      _ = ∑ k : ZMod q,ZMod.stdAddChar (k*(y - (h:ZMod q)*x⁻¹)) := by
        rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),ZMod.card]
        by_cases v : x*y = (h:ZMod q) <;> simp [point,g,e,v]
      _ = _ := by
        apply sum_congr rfl
        intro k _
        rw [reciprocalPhase,ite_eq_left g,←AddChar.map_add_eq_mul]
        congr 1
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring
  simp [point,reciprocalPhase,g]

def boxCount (q : ℕ) [NeZero q] (h A B : ℤ) (L R : ℕ) :=
  ∑ i ∈ range L,∑ j ∈ range R, point h ((A:ZMod q)+(i:ZMod q)) ((B:ZMod q)+(j:ZMod q))

def mode (q : ℕ) [NeZero q] (h A B : ℤ) (L R : ℕ) (k : ZMod q) :=
  intervalFourier q B R k * incompleteReciprocal q (-(k.val:ℤ)*h) A L

theorem expand (h A B : ℤ) (L R : ℕ) :
    (q:ℂ)*boxCount q h A B L R = ∑ k : ZMod q, mode q h A B L R k := by
  unfold boxCount
  simp only [mul_sum,orthogonal]
  simp_rw [sum_comm (s := range R) (t := univ)]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [mode,intervalFourier,incompleteReciprocal,←sum_mul,←mul_sum]

def unitCount (q : ℕ) [NeZero q] (A : ℤ) (L : ℕ) : ℂ :=
  ∑ i ∈ range L, if IsUnit ((A:ZMod q)+(i:ZMod q)) then 1 else 0

theorem constant_mode (h A B : ℤ) (L R : ℕ) :
    mode q h A B L R 0 = R*unitCount q A L := by
  simp [mode,intervalFourier,incompleteReciprocal,reciprocalPhase,unitCount,AddChar.map_zero_eq_one]

theorem range_zmod {α : Type*} [AddCommMonoid α] (f : ZMod q → α) :
    ∑ u : ZMod q, f u = ∑ k ∈ range q, f (k : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm)

theorem fluctuation (h A B : ℤ) (L R : ℕ) :
    (q:ℂ)*boxCount q h A B L R - R*unitCount q A L =
      ∑ k ∈ Ico 1 q, mode q h A B L R k := by
  rw [expand,range_zmod,sum_range_eq_add_Ico _ (NeZero.pos q),Nat.cast_zero,
    constant_mode, add_sub_cancel_left]

#print axioms orthogonal
#print axioms expand
#print axioms constant_mode
#print axioms range_zmod
#print axioms fluctuation
end LocalLegendre.RunShiftGrid
