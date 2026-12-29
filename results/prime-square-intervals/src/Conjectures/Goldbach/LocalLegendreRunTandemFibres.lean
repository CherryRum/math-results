import Conjectures.Goldbach.LocalLegendreRunNarrowEnergy

/-! Multiplicity of one product difference. Cancel the common factor in the modulus, keeping the quotient of the second coordinate. -/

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

structure Block (S : Finset ℕ) (P D : ℕ) : Prop where
  pos : 1 ≤ P
  width : 1 ≤ D
  sub : S ⊆ Icc 1 P
  low : ∀ a ∈ S, P ≤ D*a

variable {D : ℕ}

theorem fixed_difference (h : Block S P D) (i : a ∈ S) (b k : ℕ) (F : Finset (ℕ × ℕ))
    (hl : ∀ p ∈ F, p.2 ∈ S ∧ a*p.1 = b*p.2 + k) :
    F.card ≤ (D+1)*a.gcd b := by
  let g := a.gcd b
  let q := a/g
  have ap : 0 < a := (mem_Icc.mp (h.sub i)).1
  have gp : 0 < g := Nat.gcd_pos_of_pos_left b ap
  have idq : q*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have qp : 0 < q := Nat.pos_of_ne_zero (fun z => by rw [z,zero_mul] at idq; omega)
  have inj : F.card ≤ (range (D*g+1)).card := by
    apply card_le_card_of_injOn (fun x => x.2/q)
    · intro x j
      have v := (mem_Icc.mp (h.sub (hl x j).1)).2.trans (h.low a i)
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.div_le_of_le_mul
      convert v using 1
      rw [mul_left_comm,idq]
    intro x j y l e
    change x.2/q = y.2/q at e
    have r := (hl x j).2
    have t := (hl y l).2
    have m : b*x.2 ≡ b*y.2 [MOD a] := by
      have w : b*x.2+k ≡ b*y.2+k [MOD a] := by
        rw [←r,←t]
        simp [Nat.ModEq]
      exact w.add_right_cancel'
    have u : x.2 % q = y.2 % q := Nat.ModEq.cancel_left_div_gcd ap m
    have eq : x.2 = y.2 := by
      calc
        x.2 = x.2%q + q*(x.2/q) := (Nat.mod_add_div ..).symm
        _ = y.2 := by rw [e,u,Nat.mod_add_div]
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left ap (by rw [r,t,eq])) eq
  rw [card_range] at inj
  change F.card ≤ (D+1)*g
  rw [add_mul,one_mul]
  omega

theorem count_size (h : Block S P D) : S.card ≤ P := by
  have u := card_le_card h.sub
  simpa using u

#print axioms fixed_difference
#print axioms count_size
end LocalLegendre.RunTandem
