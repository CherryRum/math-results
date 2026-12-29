import Conjectures.Goldbach.LocalLegendreFermatAdaptive

namespace LocalLegendre.FermatAdaptive
open Finset FermatResidueWheel FermatWindow DivisorReadout

/-- Pending candidates passed the preliminary trial division but at least
one modular square test was inconclusive. -/
noncomputable def pending (n H L W : ℕ) [NeZero W] : Finset ℕ := by
  classical exact (window n).filter (fun m : ℕ => m.Coprime (n-H).factorial ∧
    (m:ZMod W)∈ambiguous W (Ioc n (n+L)))

private theorem prime_full {n m : ℕ} (n2 : 2≤n) (win : m∈window n) :
    m.Prime ↔ m.Coprime n.factorial := by
  have z := prime_iff (H:=0) (L:=0) (by simpa using n2) win (by simp)
  have low := (mem_Ioc.mp win).1
  have s := Nat.le_self_pow (by decide : 2≠0) n
  rw [←trial_eq (by omega : m≠1)]
  simpa [Hit] using z

/-- Exact count even when no prime is certified on the clear classes.
On pending sites one gcd with the product of the last H factors suffices. -/
theorem exact_count {n H L W : ℕ} [NeZero W] (cut : 2≤n-H)
    (budget : (H+L)^2≤2*L*(n+1)+L^2) (wsmall : W≤n) :
    ((window n).filter Nat.Prime).card=(certified n H L W).card+
      ((pending n H L W).filter (fun m => m.Coprime (n.descFactorial H))).card := by
  classical
  let P := (window n).filter Nat.Prime
  let C := certified n H L W
  have sub : C⊆P := certified_prime cut budget
  have remaining : P \ C=(pending n H L W).filter (fun m => m.Coprime (n.descFactorial H)) := by
    ext m
    constructor
    · intro hm
      obtain ⟨pr,miss⟩ := mem_sdiff.mp hm
      obtain ⟨win,mp⟩ := mem_filter.mp pr
      have full := (prime_full (by omega) win).mp mp
      rw [←Nat.factorial_mul_descFactorial (by omega : H≤n),Nat.coprime_mul_iff_right] at full
      have low := (mem_Ioc.mp win).1
      have nle := Nat.le_self_pow (by decide : 2≠0) n
      have u : IsUnit (m:ZMod W) := (ZMod.isUnit_iff_coprime ..).mpr
        (mp.coprime_iff_not_dvd.mpr (fun dv => (Nat.le_of_dvd (NeZero.pos W) dv).not_gt (by omega)))
      have bad : (m:ZMod W)∈ambiguous W (Ioc n (n+L)) := by
        by_contra clean
        exact miss (mem_filter.mpr ⟨win,((prime_iff cut win budget).mp mp).1,u,clean⟩)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨win,full.1,bad⟩,full.2⟩
    · intro hm
      obtain ⟨h,tail⟩ := mem_filter.mp hm
      obtain ⟨win,head,bad⟩ := mem_filter.mp h
      have cop := Nat.coprime_mul_iff_right.mpr ⟨head,tail⟩
      rw [Nat.factorial_mul_descFactorial (by omega : H≤n)] at cop
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨win,(prime_full (by omega) win).mpr cop⟩,
        fun h => (mem_filter.mp h).2.2.2 bad⟩
  have total := card_sdiff_add_card_eq_card sub
  rw [remaining,add_comm] at total
  exact total.symm

/-- This bounds all sites requiring the final gcd, irrespective of how many
primes the individual row contains. -/
theorem fallback_budget {k n : ℕ} (hk : 2≤k) (start : 4^(2*k)≤n) :
    let A := gain k
    A*(pending n (A*n.sqrt) (A^2) (wheel k)).card≤3*n := by
  classical
  let A := gain k
  obtain ⟨sf,odd,fac,w⟩ := band_spec hk
  let F := pending n (A*n.sqrt) (A^2) (wheel k)
  have b := possible_sites (n:=n) (L:=A^2) (F:=F) sf odd (w.trans start) (by
    intro m hm
    obtain ⟨win,_,bad⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨win,bad⟩)
  rw [fac] at b
  have power : A^3≤2^(band k).card := by
    dsimp [A,gain]; rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
  have up := (Nat.mul_le_mul_right F.card power).trans b
  have ap : 0<A := Nat.two_pow_pos _
  change A*F.card≤3*n
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ap 2)
  nlinarith only [up]

#print axioms exact_count
#print axioms fallback_budget
end LocalLegendre.FermatAdaptive
