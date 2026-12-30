import Family
import Mathlib.Data.Nat.Log

namespace NearInteger
open Finset Giuga.Divisor SignedGiuga

/-- Positive target. Allow both sides of the integer, uniformly in k. -/
def Close (n Y : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ |S n - (k:ℚ)| * (Y:ℚ)^2 ≤ 1/3

theorem separated {D k : ℕ} (hs : Squarefree D) (hk : 0 < k) :
    1 ≤ |S D - (k:ℚ)| * (D:ℚ) := by
  have hs0 := hs.ne_zero
  have e : numerator D ≠ k*D := by
    intro h
    have g : D ∣ numerator D := h.symm ▸ dvd_mul_left D k
    have u := (numerator_coprime hs).gcd_eq_one
    rw [Nat.gcd_eq_left g] at u
    rw [u, numerator,Nat.primeFactors_one, sum_empty, mul_one] at h
    omega
  have eq : (S D - (k:ℚ)) * D = ((numerator D:ℤ)-(k:ℤ)*D:ℤ) := by
    unfold S
    rw [← numerator_ratio hs0]
    push_cast
    rw [sub_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hs0)]
  have ha := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast e :
    (numerator D:ℤ) ≠ (k:ℤ)*D))
  rw [← abs_of_nonneg (Nat.cast_nonneg D : 0 ≤ (D:ℚ)),← abs_mul,eq]
  exact_mod_cast ha

theorem long_enough {n Y : ℕ} (hs : Squarefree n) (c : Close n Y) : Y < n := by
  obtain ⟨k,hk,h⟩ := c
  by_contra! ht
  have u : n ≤ Y^2 := ht.trans (Nat.le_self_pow (by decide) Y)
  have v : (n:ℚ) ≤ (Y:ℚ)^2 := by exact_mod_cast u
  have w := (separated hs hk).trans (mul_le_mul_of_nonneg_left v (abs_nonneg _))
  linarith

theorem next_bound {n Y m D p : ℕ}
    (sq : Squarefree n) (c : Close n Y) (hd : D ≤ Y) (he : m*D=n)
    (hp : p ∈ m.primeFactors) (lo : ∀ t ∈ m.primeFactors, p ≤ t) :
    p ≤ 2*m.primeFactors.card*D := by
  obtain ⟨k,hk,h⟩ := c
  have sd := sq.squarefree_of_dvd (he ▸ dvd_mul_left D m)
  have u : D ≤ Y^2 := hd.trans (Nat.le_self_pow (by decide) Y)
  have v : (D:ℚ) ≤ (Y:ℚ)^2 := by exact_mod_cast u
  have small := (mul_le_mul_of_nonneg_left v (abs_nonneg (S n-(k:ℚ)))).trans h
  have add : S n = S m + S D := by rw [←he, S_mul (he.symm ▸ sq)]
  have low : (2:ℚ)/3 ≤ S m * D := by
    have hgap := separated sd hk
    have pos : 0 ≤ S m := sum_nonneg (fun _ _ => by positivity)
    have ht : |S D - (k:ℚ)| ≤ |S n - (k:ℚ)| + S m := by
      rw [← abs_of_nonneg pos]
      convert abs_sub (S n - (k:ℚ)) (S m) using 2
      rw [add]
      ring
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg D : (0:ℚ) ≤ D)]
  have hpp : 0 < (p:ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have upper : S m * p ≤ (m.primeFactors.card:ℚ) := by
    unfold S
    rw [sum_mul]
    calc
      _ ≤ ∑ _t ∈ m.primeFactors, (1:ℚ) := by
        refine sum_le_sum fun t ht => ?_
        rw [one_div,inv_mul_le_iff₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors ht).pos :
          (0:ℚ) < t),mul_one]
        exact_mod_cast lo t ht
      _ = _ := by simp
  have hh : (p:ℚ) ≤ 2*m.primeFactors.card*(D:ℚ) := by
    linarith [mul_le_mul_of_nonneg_right low hpp.le,
      mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg D : (0:ℚ) ≤ D)]
  exact_mod_cast hh

/-- Cover truncated at Y. Later prime factors can be arbitrarily large. -/
def Cover (B Y n : ℕ) : Prop :=
  ∀ y : ℕ, 0 < y → y ≤ n → y ≤ Y → ∃ w, w ∣ n ∧ w ≤ y ∧ y < B*w

theorem extend_cover {B Y d p : ℕ} (prev : Cover B Y d)
    (hp : 0 < p) (hstep : d ≤ Y → p ≤ B*d) : Cover B Y (p*d) := by
  intro y hy hy' ly
  by_cases hsmall : y ≤ d
  · obtain ⟨w,hw,hwy,hl⟩ := prev y hy hsmall ly
    exact ⟨w,dvd_mul_of_dvd_right hw p,hwy,hl⟩
  by_cases hmid : y < p
  · exact ⟨d,dvd_mul_left _ _,le_of_not_ge hsmall,hmid.trans_le (hstep (by omega))⟩
  have hdiv : y / p ≤ d :=
    Nat.le_of_mul_le_mul_left ((Nat.mul_div_le y p).trans hy') hp
  obtain ⟨w,hw,hwy,hl⟩ := prev _ (Nat.div_pos (le_of_not_gt hmid) hp) hdiv
    ((Nat.div_le_self _ _).trans ly)
  refine ⟨p*w,Nat.mul_dvd_mul_left p hw,
    (Nat.mul_le_mul_left _ hwy).trans (Nat.mul_div_le y p),?_⟩
  exact ((Nat.div_lt_iff_lt_mul hp).mp hl).trans_eq (by ring)

/-- Adapted from the induction in Giuga.Divisor.prefix_interval. -/
theorem initial {n Y : ℕ} (sq : Squarefree n) (c : Close n Y)
    (s : Finset ℕ) (hsub : s ⊆ n.primeFactors)
    (hinit : ∀ p ∈ s, ∀ q ∈ n.primeFactors, q < p → q ∈ s) :
    Cover (2*n.primeFactors.card+2) Y (∏ p ∈ s, p) := by
  have hprod := Nat.prod_primeFactors_of_squarefree sq
  induction s using Finset.induction_on_max with
  | empty =>
    rw [prod_empty]
    intro y hy hy' _
    exact ⟨1, dvd_refl _, hy, by rw [mul_one]; omega⟩
  | insert p s hmax ih =>
    have hp := hsub (mem_insert_self p s)
    have hs : s ⊆ n.primeFactors := fun _ hq => hsub (mem_insert_of_mem hq)
    have hns : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    have prev := ih hs (by
      intro a ha q hq hqa
      exact (mem_insert.mp (hinit a (mem_insert_of_mem ha) q hq hqa)).resolve_left
        (hqa.trans (hmax a ha)).ne)
    let t := n.primeFactors \ s
    have hpm : p ∈ t := mem_sdiff.mpr ⟨hp, hns⟩
    have hmin : ∀ q ∈ t, p ≤ q := by
      intro q hq
      obtain ⟨hq', hnq⟩ := mem_sdiff.mp hq
      by_contra! hlt
      exact hnq ((mem_insert.mp (hinit p (mem_insert_self p s) q hq' hlt)).resolve_left hlt.ne)
    have hfac : (∏ q ∈ t, q).primeFactors = t :=
      Nat.primeFactors_prod fun q hq => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
    have hmd : (∏ q ∈ t, q) * (∏ q ∈ s, q) = n := (prod_sdiff hs).trans hprod
    rw [prod_insert hns]
    refine extend_cover prev (Nat.prime_of_mem_primeFactors hp).pos ?_
    intro hD
    have hl := next_bound (p:=p) sq c hD hmd (by rwa [hfac]) (by rwa [hfac])
    rw [hfac] at hl
    have ht := card_le_card (show t ⊆ n.primeFactors from sdiff_subset)
    exact hl.trans (Nat.mul_le_mul_right _ (by omega))

theorem erase_factor {n Y : ℕ} (sq : Squarefree n) (c : Close n Y) (hy : 0 < Y) :
    ∃ w, w ∣ n ∧ w ≤ Y ∧ Y < (2*n.primeFactors.card+2)*w := by
  have h := initial sq c n.primeFactors (Subset.refl _) (fun _ _ _ u _ => u)
  rw [Nat.prod_primeFactors_of_squarefree sq] at h
  exact h Y hy (long_enough sq c).le le_rfl

#print axioms erase_factor
end NearInteger
