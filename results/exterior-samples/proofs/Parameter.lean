import Exact

open Real Set
namespace ConjectureLab.Brocard.Spill
noncomputable section

/-- The contact point is determined by the budget, including at the junction. -/
theorem budgetInjective : Set.InjOn budget (Ioc (0:ℝ) (1/2)) := by
  intro h hh k hk eq
  have l := budgetMin hh.1 hh.2
  rw [eq] at l
  have j := l.unique (budgetMin hk.1 hk.2)
  rw [one_div,one_div,inv_inj] at j
  have arg (x : ℝ) (hx : x ∈ Ioc (0:ℝ) (1/2)) : π*x ∈ Icc (-(π/2)) (π/2) :=
    ⟨by nlinarith [pi_pos,hx.1],by nlinarith [pi_pos,hx.2]⟩
  exact mul_left_cancel₀ pi_pos.ne' (strictMonoOn_sin.injOn (arg h hh) (arg k hk)
    (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) j))

/-- A closed-form point on the curved branch. -/
theorem unitExample : IsLeast (modeCosts (1/6 - (2-√3)/π)) 1 := by
  have eq : 2*1*sin (π*(1/6)) = 1 := by
    rw [show π*(1/6) = π/6 by ring,sin_pi_div_six]
    norm_num
  have t := exactCost (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) < 1/6)
    (by norm_num) eq.le (.inr eq)
  rw [show π*(1/6) = π/6 by ring,cos_pi_div_six,
      show 2*1*(1-√3/2) = 2-√3 by ring] at t
  exact t

#print axioms budgetInjective
#print axioms unitExample
end
end ConjectureLab.Brocard.Spill
