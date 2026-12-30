import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Ring

/-!
An isolated prime at any prescribed odd index in a finite initial piece of
the progression 2 + k j. Both choices of a prime use Dirichlet's theorem.
-/
namespace PrimeRows
open Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-- All the unwanted indices can be excluded using a single modulus. -/
lemma distinct_terms {p u r j M : ℕ} (pr : p.Prime) (big : 2*M < p)
    (eq : p = u*r+2) (rM : r ≤ M) (jM : j ≤ M) (ne : j ≠ r) :
    p.Coprime (u*j+2) := by
  rw [pr.coprime_iff_not_dvd]
  intro dvd
  have a : (u*j+2)*r ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dvd r)
  have b : (u*r+2)*j ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [← eq]; exact dvd_mul_right _ _)
  have c := a.trans b.symm
  rw [add_mul,add_mul,mul_right_comm u r j] at c
  have d := Nat.ModEq.add_left_cancel' _ c
  have := d.eq_of_lt_of_lt (by omega) (by omega)
  omega

/-- For each odd r and M ≥ r, arbitrarily large positive odd k give precisely
one prime among 2 + k j, j = 1,...,M, at j = r. The index zero is excluded. -/
theorem isolated (r M B : ℕ) (odd : Odd r) (rM : r ≤ M) :
    ∃ k : ℕ, B < k ∧ Odd k ∧
      ∀ j : ℕ, 0 < j → j ≤ M → ((k*j+2).Prime ↔ j=r) := by
  have rp := odd.pos
  obtain ⟨p,hp,pr,con⟩ := Nat.forall_exists_prime_gt_and_modEq (2*M+2)
    rp.ne' (Nat.coprime_two_left.mpr odd)
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (show 2 ≤ p by omega)).mp con.symm
  have eq : p = u*r+2 := by rw [mul_comm u r];omega
  let S := (Icc 1 M).erase r
  let Q := ∏ j ∈ S, (u*j+2)
  have Qp : 0 < Q := prod_pos fun i _ => by omega
  have co : p.Coprime (r*Q) := by
    refine Nat.Coprime.mul_right (pr.coprime_iff_not_dvd.mpr
      (fun h => (Nat.le_of_dvd rp h).not_gt (by omega))) (Nat.Coprime.prod_right ?_)
    intro j hj
    exact distinct_terms pr (by omega) eq rM (mem_Icc.mp (mem_erase.mp hj).2).2
      (mem_erase.mp hj).1
  obtain ⟨q,hq,qr,conq⟩ := Nat.forall_exists_prime_gt_and_modEq (p+B*r)
    (mul_pos rp Qp).ne' co
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' (show p ≤ q by omega)).mp conq.symm
  let k := u+Q*v
  have f : q = k*r+2 := by
    have h : k*r+2 = u*r+2+r*Q*v := by unfold k;ring
    rw [h,← eq];omega
  have large : u+B < k := by
    apply Nat.lt_of_mul_lt_mul_right (a:=r) (b:=u+B) (c:=k)
    rw [add_mul]
    omega
  have ok : Odd (k*r) := Nat.odd_iff.mpr (by
    have := Nat.odd_iff.mp (qr.odd_of_ne_two (by omega));omega)
  refine ⟨k,by omega,(Nat.odd_mul.mp ok).1,fun j jp jm => ⟨?_,?_⟩⟩
  · intro prime
    by_contra ne
    have jS : j ∈ S := mem_erase.mpr ⟨ne,mem_Icc.mpr ⟨jp,jm⟩⟩
    have m : u*j+2 ∣ Q := dvd_prod_of_mem (fun j => u*j+2) jS
    have dv : u*j+2 ∣ k*j+2 := by
      rw [show k*j+2=(u*j+2)+Q*v*j by unfold k;ring]
      exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left m _) _)
    have lt := Nat.mul_lt_mul_of_pos_right (show u<k by omega) jp
    rcases prime.eq_one_or_self_of_dvd _ dv with h|h <;> omega
  · intro e
    rw [e,← f]
    exact qr

#print axioms isolated
end PrimeRows
