module
public import Conjectures.Goldbach.LocalSquareGapGeometry
public import Mathlib.NumberTheory.LSeries.WeakPNT

@[expose] public section
namespace LocalGoldbach.SquareRichIntervals
open Finset Filter Chebyshev

def primes (n : ℕ) : Finset ℕ := ((n+1)^2).primesLE \ (n^2).primesLE

theorem mem_primes {p n : ℕ} :
    p ∈ primes n ↔ p.Prime ∧ n^2 < p ∧ p < (n+1)^2 := by
  unfold primes
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨h,hp⟩,he⟩
    exact ⟨hp,lt_of_not_ge (fun h' => he ⟨h',hp⟩),
      lt_of_le_of_ne h (SquareGapGeometry.prime_ne_square hp _)⟩
  · rintro ⟨hp,hl,hu⟩
    exact ⟨⟨hu.le,hp⟩,fun he => hl.not_ge he.1⟩

noncomputable def mass (n : ℕ) := ∑ p ∈ primes n, Real.log p

private theorem mass_eq (n : ℕ) :
    mass n = theta (((n+1)^2 : ℕ) : ℝ) - theta ((n^2 : ℕ) : ℝ) := by
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,mass,primes,eq_sub_iff_add_eq,
    sum_sdiff (Nat.primesLE_mono (Nat.pow_le_pow_left (by omega : n ≤ n+1) 2))]

theorem card_primes_le (n : ℕ) : (primes n).card ≤ 2*n := by
  have h : primes n ⊆ Ico (n^2+1) ((n+1)^2) :=
    fun p hp => mem_Ico.mpr ⟨(mem_primes.mp hp).2.1,(mem_primes.mp hp).2.2⟩
  have hh := card_le_card h
  rw [Nat.card_Ico,show (n+1)^2 = n^2+2*n+1 by ring] at hh
  omega

noncomputable def logBound (N : ℕ) : ℝ := Real.log (((2*N)^2 : ℕ) : ℝ)

theorem mass_le_count {n N : ℕ} (hn : n < 2*N) :
    mass n ≤ (primes n).card * logBound N := by
  unfold mass
  calc
    _ ≤ ∑ _p ∈ primes n, logBound N := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hprime,_,hr⟩ := mem_primes.mp hp
      apply Real.log_le_log (by exact_mod_cast hprime.pos)
      exact_mod_cast hr.le.trans (Nat.pow_le_pow_left hn 2)
    _ = _ := by simp

theorem band_mass_identity (N : ℕ) :
    ∑ j ∈ range N, mass (N+j) = theta ((2*(N:ℝ))^2) - theta ((N:ℝ)^2) := by
  let f (j : ℕ) := theta (((N+j)^2 : ℕ) : ℝ)
  have he (j : ℕ) : mass (N+j) = f (j+1)-f j := by rw [mass_eq]; simp [f,Nat.add_assoc]
  simp_rw [he]
  rw [sum_range_sub]
  simp [f,two_mul]

theorem eventual_mass_sum :
    ∀ᶠ N : ℕ in atTop, 2*(N:ℝ)^2 ≤ ∑ j ∈ range N, mass (N+j) := by
  have ht := tendsto_theta_div_atTop
  have ho := ht.eventually (eventually_lt_nhds (show (1:ℝ) < 6/5 by norm_num))
  have hu := ht.eventually (eventually_gt_nhds (show (4/5:ℝ) < 1 by norm_num))
  obtain ⟨A,hA⟩ := eventually_atTop.mp (ho.and hu)
  filter_upwards [eventually_ge_atTop (max 1 ⌈A⌉₊)] with N hN
  have hn : 0 < N := (le_max_left 1 _).trans hN
  have ha : A ≤ (N:ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans hN)
  have hlow := (hA ((N:ℝ)^2) (by nlinarith [show (1:ℝ) ≤ N by exact_mod_cast hn])).1
  have hhigh := (hA ((2*(N:ℝ))^2) (by nlinarith [show (1:ℝ) ≤ N by exact_mod_cast hn])).2
  change theta _ / _ < _ at hlow
  change _ < theta _ / _ at hhigh
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have h1 := (div_lt_iff₀ (by positivity)).mp hlow
  have h2 := (lt_div_iff₀ (by positivity)).mp hhigh
  rw [band_mass_identity]
  nlinarith

noncomputable def rich (N : ℕ) : Finset ℕ := by
  classical exact (range N).filter (fun j => (N:ℝ) ≤ mass (N+j))

/-- At every sufficiently large scale many square intervals each have a large
prime count. Both bounds come from the prime number theorem in Mathlib. -/
theorem eventual_rich_count :
    ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ 4*(rich N).card*logBound N := by
  classical
  filter_upwards [eventual_mass_sum,eventually_ge_atTop 1] with N hmass hn
  have hlog : 0 ≤ logBound N := by
    unfold logBound
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_pow 2 (2*N) (by omega)
  have hsum : ∑ j ∈ range N, mass (N+j) ≤
      (N:ℝ)^2 + (rich N).card * (4*N*logBound N) := by
    calc
      _ ≤ ∑ j ∈ range N, ((N:ℝ) + if (N:ℝ) ≤ mass (N+j) then 4*N*logBound N else 0) := by
        apply sum_le_sum
        intro j hj
        have hj' : j < N := mem_range.mp hj
        split_ifs with h
        · have hc : ((primes (N+j)).card:ℝ) ≤ 4*N := by
            exact_mod_cast (show (primes (N+j)).card ≤ 4*N by have := card_primes_le (N+j); omega)
          have hm := (mass_le_count (by omega : N+j < 2*N)).trans (mul_le_mul_of_nonneg_right hc hlog)
          linarith [Nat.cast_nonneg (α := ℝ) N]
        · linarith
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [rich,pow_two]
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  by_contra! hc
  nlinarith [mul_lt_mul_of_pos_left hc hn']

theorem surviving_count {N j : ℕ} (hj : j ∈ rich N) (S : Finset ℕ) :
    (N:ℝ) ≤ (((primes (N+j) \ S).card:ℝ) + S.card) * logBound N := by
  classical
  obtain ⟨hN,hm⟩ := mem_filter.mp hj
  have hjN := mem_range.mp hN
  have hlog : 0 ≤ logBound N := by
    unfold logBound
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_pow 2 (2*N) (by omega)
  exact hm.trans ((mass_le_count (by omega : N+j < 2*N)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card_sdiff_add_card :
      (primes (N+j)).card ≤ (primes (N+j) \ S).card + S.card)) hlog))

theorem survive_small_sample {N j : ℕ} (hj : j ∈ rich N) {S : Finset ℕ}
    (hs : (S.card:ℝ) * logBound N ≤ N/2) :
    (N:ℝ)/2 ≤ ((primes (N+j) \ S).card:ℝ) * logBound N := by
  have hm := surviving_count hj S
  rw [add_mul] at hm
  linarith

#print axioms eventual_rich_count
#print axioms survive_small_sample
#print axioms surviving_count
end LocalGoldbach.SquareRichIntervals
