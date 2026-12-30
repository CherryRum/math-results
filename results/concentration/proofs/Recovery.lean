import Mass

/-! Counting the part of an interval supported on products of size at least H.
The statement uses unnormalised probabilities and arbitrary interval endpoints. -/
namespace ReciprocalLaw
open Finset

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- A deletion argument, phrased so the removed divisor may depend on n. -/
theorem weighted_recovery {P k Y r : ℕ} {a b : F} (hp : Squarefree P) (hk : 0 < k)
    (hlen : b-a < 1/(Y:F)^(2*k)) (s : Finset ℕ)
    (h : ∀ n ∈ s, n ∣ P ∧ (S k n:F) ∈ Set.Icc a b ∧
      ∃ W, W ∣ n ∧ W ≤ Y ∧ r ≤ W.totient) :
    r * ∑ n ∈ s, mass P n ≤ P := by
  classical
  have hx : ∀ n, ∃ C W, n ∈ s → n=C*W ∧ W ≤ Y ∧ r ≤ W.totient := by
    intro n
    by_cases hn : n ∈ s
    · obtain ⟨W,⟨C,e⟩,l,u⟩ := (h n hn).2.2
      exact ⟨C,W,fun _ => ⟨e.trans (mul_comm _ _),l,u⟩⟩
    exact ⟨0,0,fun g => (hn g).elim⟩
  choose C W e using hx
  have div (n) (hn : n ∈ s) : C n * W n ∣ P := (e n hn).1 ▸ (h n hn).1
  have inj : Set.InjOn C ↑s := by
    intro n hn m hm eq
    obtain ⟨en,yn,_⟩ := e n hn
    obtain ⟨em,ym,_⟩ := e m hm
    have un := hp.squarefree_of_dvd (div n hn)
    have um := hp.squarefree_of_dvd (div m hm)
    have vn := (h n hn).2.1
    have vm := (h m hm).2.1
    rw [en] at vn
    rw [em] at vm
    rw [eq] at un vn en
    have w := unique_in_interval hk un um (Nat.cast_le.mpr yn) (Nat.cast_le.mpr ym) hlen vn vm
    exact en.trans ((congrArg (fun j => C m * j) w).trans em.symm)
  calc
    _ = ∑ n ∈ s, r * mass P n := mul_sum _ _ _
    _ ≤ ∑ n ∈ s, mass P (C n) := by
      apply sum_le_sum
      intro n hn
      rw [erase_weight hp (div n hn), ← (e n hn).1, mul_comm r]
      exact Nat.mul_le_mul_left _ (e n hn).2.2
    _ = ∑ d ∈ s.image C, mass P d := (sum_image inj).symm
    _ ≤ ∑ d ∈ P.divisors, mass P d := by
      apply sum_le_sum_of_subset
      intro d hd
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans (div n hn),hp.ne_zero⟩
    _ = P := total P

theorem large_mass {P k Y H r : ℕ} {a b : F} (hp : Squarefree P) (hk : 0 < k)
    (small : ∀ p ∈ P.primeFactors, p ≤ Y) (hh : 0 < H) (hy : H^2 ≤ Y)
    (hr : 2*r^2 ≤ H) (hlen : b-a < 1/(Y:F)^(2*k)) (s : Finset ℕ)
    (h : ∀ n ∈ s, n ∣ P ∧ (S k n:F) ∈ Set.Icc a b ∧ H ≤ n) :
    r * ∑ n ∈ s, mass P n ≤ P := by
  apply weighted_recovery hp hk hlen
  intro n hn
  obtain ⟨hd,hi,lo⟩ := h n hn
  have hs := hp.squarefree_of_dvd hd
  have he := Nat.prod_primeFactors_of_squarefree hs
  have bound : ∀ p ∈ n.primeFactors, p ≤ Y := by
    intro p h1
    exact small p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h1,
      (Nat.dvd_of_mem_primeFactors h1).trans hd,hp.ne_zero⟩)
  obtain ⟨w,hw,l,u⟩ := middle_factor hh hy n.primeFactors bound (lo.trans_eq he.symm)
  rw [he] at hw
  refine ⟨hd,hi,w,hw,u,?_⟩
  have z := (hr.trans l).trans (totient_lower (hs.squarefree_of_dvd hw))
  by_contra! h'
  have h'' := Nat.pow_le_pow_left h' 2
  rw [show (w.totient+1)^2 = w.totient^2 + 2*w.totient + 1 by ring] at h''
  omega

/-- Apart from the products 1 and 2 a short interval can carry at most
half of the largest single weight, plus the controlled large-product mass. -/
theorem half_peak {P k Y H r : ℕ} {a b : F} (hp : Squarefree P) (hk : 0 < k)
    (small : ∀ p ∈ P.primeFactors, p ≤ Y) (hh : 0 < H) (hy : H^2 ≤ Y)
    (hr : 2*r^2 ≤ H) (hlen : b-a < 1/(Y:F)^(2*k)) (s : Finset ℕ)
    (h : ∀ n ∈ s, n ∣ P ∧ (S k n:F) ∈ Set.Icc a b ∧ n ≠ 1 ∧ n ≠ 2) :
    2*r * ∑ n ∈ s, mass P n ≤ r*P.totient + 2*P := by
  classical
  have upper : r * ∑ n ∈ s with ¬n < H, mass P n ≤ P := by
    apply large_mass hp hk small hh hy hr hlen
    intro n hn
    obtain ⟨ha,hu⟩ := mem_filter.mp hn
    exact ⟨(h n ha).1,(h n ha).2.1,le_of_not_gt hu⟩
  have lower : 2 * ∑ n ∈ s with n < H, mass P n ≤ P.totient := by
    let t := s.filter (fun n => n < H)
    change 2 * ∑ n ∈ t, mass P n ≤ _
    by_cases he : t.Nonempty
    · obtain ⟨n,hn⟩ := he
      obtain ⟨hn',hnH⟩ := mem_filter.mp hn
      obtain ⟨dn,in',hn1,hn2⟩ := h n hn'
      have e : t = {n} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨hn,?_⟩
        intro m hm
        obtain ⟨hm',hmH⟩ := mem_filter.mp hm
        have ly := (Nat.le_self_pow (by decide : 2 ≠ 0) H).trans hy
        apply unique_in_interval (C:=1) hk (by rw [one_mul]; exact hp.squarefree_of_dvd (h m hm').1)
          (by rw [one_mul]; exact hp.squarefree_of_dvd dn)
          (Nat.cast_le.mpr (hmH.le.trans ly)) (Nat.cast_le.mpr (hnH.le.trans ly)) hlen
        · rw [one_mul]; exact (h m hm').2.1
        · rw [one_mul]; exact in'
      rw [e,sum_singleton]
      exact weight_gap hp dn hn1 hn2
    · rw [not_nonempty_iff_eq_empty.mp he,sum_empty,mul_zero]
      exact Nat.zero_le _
  rw [← sum_filter_add_sum_filter_not s (fun n => n < H) (mass P)]
  rw [mul_add, mul_assoc, mul_assoc, mul_left_comm 2 r]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ lower) (Nat.mul_le_mul_left _ upper)

#print axioms weighted_recovery
#print axioms large_mass
#print axioms half_peak
end ReciprocalLaw
