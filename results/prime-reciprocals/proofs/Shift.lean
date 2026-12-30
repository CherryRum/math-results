import Weighted
import Mathlib.Tactic.LinearCombination

namespace Weighted
open Giuga.Divisor Finset SignedGiuga

theorem restrict_num {D r : ℕ} (hn : D*r ≠ 0) :
    numerator (D*r) ≡ numerator D * r [MOD D] := by
  obtain ⟨hd,hr⟩ := mul_ne_zero_iff.mp hn
  have hsub : D.primeFactors ⊆ (D*r).primeFactors := by
    rw [Nat.primeFactors_mul hd hr]
    exact subset_union_left
  unfold numerator
  rw [← sum_sdiff hsub, sum_mul]
  have hz : (∑ p ∈ (D*r).primeFactors \ D.primeFactors, D*r/p) ≡ 0 [MOD D] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    refine dvd_sum fun p hp => ?_
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    rw [Nat.primeFactors_mul hd hr] at h₁
    have hpr := Nat.dvd_of_mem_primeFactors ((mem_union.mp h₁).resolve_left h₂)
    rw [Nat.mul_div_assoc D hpr]
    exact dvd_mul_right _ _
  have hu : (∑ p ∈ D.primeFactors, D*r/p) = ∑ p ∈ D.primeFactors, D/p*r := by
    apply sum_congr rfl
    intro p hp
    rw [mul_comm D r,Nat.mul_div_assoc r (Nat.dvd_of_mem_primeFactors hp),mul_comm]
  simpa only [zero_add,hu] using hz.add (Nat.ModEq.refl (n:=D) (∑ p ∈ D.primeFactors, D*r/p))

theorem restrict_good {D r b : ℕ} {h : ℤ} (hn : D*r ≠ 0) (hg : Good b h (D*r)) :
    (b:ℤ)*numerator D*r ≡ h [ZMOD (D:ℤ)] := by
  have h₁ := Int.natCast_modEq_iff.mpr ((restrict_num hn).mul_left b)
  rw [← mul_assoc, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at h₁
  have h₂ : ((b*numerator (D*r):ℕ):ℤ) ≡ h [ZMOD ((D*r:ℕ):ℤ)] :=
    (Int.modEq_iff_dvd.mpr ((good_iff hn).mp hg)).symm
  rw [Nat.cast_mul] at h₂
  exact h₁.symm.trans (h₂.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)))

theorem at_p {p r b : ℕ} {h : ℤ} (hp : p.Prime) (hr : r ≠ 0)
    (hg : Good b h (p*r)) : (p:ℤ) ∣ (b:ℤ)*r-h := by
  have hnum : numerator p = 1 := by simp [numerator,hp.primeFactors,Nat.div_self hp.pos]
  have e := restrict_good (mul_ne_zero hp.ne_zero hr) hg
  rw [hnum, Nat.cast_one, mul_one] at e
  exact e.symm.dvd

/-- The shift depends only on D. The multipliers b and h may vary freely,
and no reference solution is required. -/
theorem universal_shift {D : ℕ} (hs : Squarefree D) :
    ∃ c : ℤ, (D:ℤ) ∣ c*numerator D-1 ∧
      ∀ (b q m : ℕ) (h z : ℤ), q.Prime → D.Coprime q → D*q*m ≠ 0 →
      Good b h (D*q*m) → (q:ℤ)*z = (b:ℤ)*D*m - h →
      (D:ℤ)^2 ∣ ((q:ℤ)+D*c)*z+h := by
  obtain ⟨u,c,hc⟩ := (numerator_coprime hs).isCoprime
  refine ⟨c, ⟨-u, by linarith⟩, ?_⟩
  intro b q m h z _hp hcop hn hg hz
  rw [mul_assoc] at hn hg
  obtain ⟨w,hw⟩ := (restrict_good hn hg).dvd
  rw [Nat.cast_mul] at hw
  have t : (D:ℤ) ∣ (q:ℤ) * ((b:ℤ)*m+c*z) := by
    refine ⟨(b:ℤ)*m*q*u+c*b*m-c*w, ?_⟩
    linear_combination c*hz - c*hw - (b:ℤ)*m*q*hc
  obtain ⟨v,hv⟩ := hcop.isCoprime.dvd_of_dvd_mul_left t
  refine ⟨v, ?_⟩
  linear_combination hz + (D:ℤ)*hv

/-- A single graph contains all reduced completions for fixed D and h. -/
theorem graph {D : ℕ} (hs : Squarefree D) :
    ∃ a : ℤ, ∀ (b q m : ℕ) (h : ℤ), q.Prime → D.Coprime q → D*q*m ≠ 0 →
      Good b h (D*q*m) →
      ∃ z : ℤ, (q:ℤ)*z = (b:ℤ)*D*m - h ∧ (D:ℤ)^2 ∣ ((q:ℤ)+a)*z+h := by
  obtain ⟨c,_,v⟩ := universal_shift hs
  refine ⟨(D:ℤ)*c, ?_⟩
  intro b q m h hp hq hn hg
  have he : D*q*m = q*(D*m) := by ring
  obtain ⟨z,hz⟩ := at_p hp (mul_ne_zero_iff.mp (he ▸ hn : q*(D*m) ≠ 0)).2
    (he ▸ hg : Good b h (q*(D*m)))
  rw [Nat.cast_mul,← mul_assoc] at hz
  exact ⟨z,hz.symm,v b q m h z hp hq hn hg hz.symm⟩

#print axioms graph
end Weighted
