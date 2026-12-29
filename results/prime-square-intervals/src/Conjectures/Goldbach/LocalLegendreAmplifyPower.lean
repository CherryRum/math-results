import AnalyticNumberTheory.PrimeDistribution.HuxleyTypeI
import AnalyticNumberTheory.DivisorProblems.DivisorPowerMeans

/-! Amplify a dyadic detector using an arbitrary integral power. Multiplication
is grouped by the product of the indices. We keep the lower edge of the
support, which is essential in the large-value estimate. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.Amplify
set_option maxHeartbeats 1300000

theorem polynomial_power {M : ℕ} (a : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ n.divisors.card) (lo : ∀ n, n < M → a n = 0) (k : ℕ) :
    ∃ b : ℕ → ℂ, (∀ s, dirichletPoly b ((2*M)^k) s = (dirichletPoly a (2*M) s)^k) ∧
      (∀ n ∈ Icc 1 ((2*M)^k), ‖b n‖ ≤ (n.divisors.card:ℝ)^(2*k)) ∧
      (∀ n, n < M^k → b n = 0) := by
  induction k with
  | zero =>
    refine ⟨fun n => if n=1 then 1 else 0,?_,?_,?_⟩
    · intro s; simp [dirichletPoly]
    · simp
    · intro n h; simp [show n≠1 by rw [pow_zero] at h; omega]
  | succ k ih =>
    obtain ⟨b,eq,bnd,low⟩ := ih
    let F := Icc 1 ((2*M)^k) ×ˢ Icc 1 (2*M)
    let f (p : ℕ × ℕ) := p.1*p.2
    let fiber (n : ℕ) := F.filter fun p => f p = n
    let c (n : ℕ) := ∑ p ∈ fiber n, b p.1 * a p.2
    have mem {n : ℕ} {p : ℕ × ℕ} (h : p ∈ fiber n) :
        p.1 ∈ Icc 1 ((2*M)^k) ∧ p.2 ∈ Icc 1 (2*M) ∧ p.1*p.2 = n := by
      obtain ⟨m,t⟩ := mem_filter.mp h
      exact ⟨(mem_product.mp m).1,(mem_product.mp m).2,t⟩
    refine ⟨c,?_,?_,?_⟩
    · intro s
      have maps (p : ℕ × ℕ) (h : p ∈ F) : f p ∈ Icc 1 ((2*M)^(k+1)) := by
        obtain ⟨u,v⟩ := mem_product.mp h
        rw [mem_Icc,pow_succ]
        exact ⟨Nat.mul_pos (mem_Icc.mp u).1 (mem_Icc.mp v).1,
          Nat.mul_le_mul (mem_Icc.mp u).2 (mem_Icc.mp v).2⟩
      rw [pow_succ (dirichletPoly ..),←eq]
      unfold dirichletPoly
      rw [sum_mul_sum]
      have hh := sum_fiberwise_of_maps_to maps (fun p : ℕ × ℕ =>
        b p.1*(p.1:ℂ)^(-s)*(a p.2*(p.2:ℂ)^(-s)))
      rw [show F = Icc 1 ((2*M)^k) ×ˢ Icc 1 (2*M) from rfl,sum_product] at hh
      apply Eq.trans _ hh
      apply sum_congr rfl
      intro n _
      unfold c fiber
      rw [sum_mul]
      apply sum_congr rfl
      intro p h
      rw [←(mem h).2.2,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
      ring
    · intro n hn
      have np : n≠0 := (show 0<n from (mem_Icc.mp hn).1).ne'
      have div1 {p : ℕ × ℕ} (h : p ∈ fiber n) : p.1 ∣ n :=
        ⟨p.2,(mem h).2.2.symm⟩
      have cnt : (fiber n).card ≤ n.divisors.card := by
        apply card_le_card_of_injOn Prod.fst
        · intro p hp; exact Nat.mem_divisors.mpr ⟨div1 hp,np⟩
        · intro p hp q hq he
          obtain ⟨u,_,v⟩ := mem hp
          exact Prod.ext he (Nat.eq_of_mul_eq_mul_left (mem_Icc.mp u).1
            (v.trans (by rw [he]; exact (mem hq).2.2.symm)))
      let D := (n.divisors.card:ℝ)
      have step (p : ℕ × ℕ) (h : p ∈ fiber n) : ‖b p.1*a p.2‖ ≤ D^(2*k)*D := by
        obtain ⟨u,_,v⟩ := mem h
        have l : (p.1.divisors.card:ℝ) ≤ D :=
          Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd np (div1 h)))
        have r : (p.2.divisors.card:ℝ) ≤ D := Nat.cast_le.mpr
          (card_le_card (Nat.divisors_subset_of_dvd np ⟨p.1,by rw [←v,mul_comm]⟩))
        rw [norm_mul]
        exact mul_le_mul ((bnd p.1 u).trans (pow_le_pow_left₀ (by positivity) l _))
          ((ha p.2).trans r) (norm_nonneg _) (by unfold D; positivity)
      apply (norm_sum_le ..).trans
      apply (sum_le_sum step).trans
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cnt)
        (by unfold D; positivity : 0≤D^(2*k)*D)).trans_eq
      unfold D
      rw [mul_add,pow_add]; ring
    · intro n hn
      apply sum_eq_zero
      intro p hp
      by_cases u : p.1 < M^k
      · rw [low _ u,zero_mul]
      by_cases v : p.2 < M
      · rw [lo _ v,mul_zero]
      exact absurd (show M^(k+1)≤n by
        rw [pow_succ,←(mem hp).2.2]; exact Nat.mul_le_mul (le_of_not_gt u) (le_of_not_gt v))
        (not_le.mpr hn)

#print axioms polynomial_power
end LocalLegendre.Amplify
