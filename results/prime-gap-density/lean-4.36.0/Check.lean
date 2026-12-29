import MomentToIntervals
open Filter Asymptotics

example
    (moment : (fun N : ℕ => ∑ i ∈ Finset.range N,
      ((Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i : ℕ) : ℝ) ^ 2) =O[atTop]
        fun N : ℕ => (N : ℝ) * (Real.log N)^4) :
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto
        (fun X : ℝ =>
          (Set.ncard {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
              ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)} : ℝ) / X)
        Filter.atTop (nhds 0) :=
  PrimeGapDensity.ofMoment moment

#print axioms PrimeGapDensity.count
#print axioms PrimeGapDensity.ofMoment
