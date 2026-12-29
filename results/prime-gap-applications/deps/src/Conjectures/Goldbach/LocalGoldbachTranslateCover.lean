module
public import Conjectures.Goldbach.LocalLegendreCertificates

@[expose] public section
namespace LocalGoldbach.TranslateCover

/-- A Lucas certificate row refers only to earlier prime factors. -/
structure Row where
  p : ℕ
  base : ℕ
  parents : List ℕ
  deriving Inhabited

def row (rs : Array Row) (i : ℕ) := rs[i]?.getD default

def passes (rs : Array Row) (i : ℕ) : Bool :=
  let s := row rs i
  let fs := s.parents.map (fun j => (row rs j).p)
  decide (s.p = 2 ∨ ((∀ j ∈ s.parents, j < i) ∧ fs.prod = s.p-1 ∧
    Nat.powMod s.base (s.p-1) s.p = 1%s.p ∧
    ∀ q ∈ fs, Nat.powMod s.base ((s.p-1)/q) s.p ≠ 1%s.p))

theorem certified_rows {rs : Array Row} (h : (List.range rs.size).all (passes rs) = true)
    {i : ℕ} (hi : i < rs.size) : (row rs i).p.Prime := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hv := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    rcases of_decide_eq_true hv with htwo | ⟨hprev,hprod,hpow,hsmall⟩
    · rw [htwo]; exact Nat.prime_two
    · apply LegendreCertificates.prime_of_certificate _ _ _ hprod _ hpow hsmall
      intro q hq
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      exact ih j (hprev _ hj) ((hprev _ hj).trans hi)

theorem prime_of_gcd {p W : ℕ} (hp : 600 < p) (hu : p < 601^2) (hc : p.Coprime W)
    (hw : ∀ d : Fin 600, d.val+1 ∣ W) : p.Prime := by
  by_contra he
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) he
  have ht : p.minFac ≤ 600 := by
    by_contra! hh
    exact (not_lt_of_ge ((Nat.pow_le_pow_left hh 2).trans hs)) hu
  have hpos := Nat.minFac_pos p
  have hd := hw ⟨p.minFac-1,by omega⟩
  have hdiv : p.minFac ∣ W := by simpa [Nat.sub_add_cancel hpos] using hd
  exact (Nat.minFac_prime (by omega : p ≠ 1)).coprime_iff_not_dvd.mp
    (hc.coprime_dvd_left (Nat.minFac_dvd _)) hdiv

/-- Every bounded bank misses entire blocks of consecutively spaced even targets,
at arbitrarily large starting points. -/
theorem arbitrarily_long_missed_blocks (B L T : ℕ) :
    ∃ E : ℕ, Even E ∧ T < E ∧ ∀ j < L, ∀ p ≤ B, ¬(E+2*j-p).Prime := by
  let D := 2*(B+2)
  let H := D+2*L
  let A := 2*(T+1)*H.factorial
  have hf := Nat.factorial_pos H
  have hA : 2*(T+1) ≤ A := Nat.le_mul_of_pos_right _ hf
  refine ⟨A+D,⟨(T+1)*H.factorial+B+2,by dsimp [A,D];ring⟩,by omega,?_⟩
  intro j hj p hp
  let d := D+2*j-p
  have hlow : 2 ≤ d := by dsimp [d,D]; omega
  have hhigh : d ≤ H := by dsimp [d,H]; omega
  have hdiv : d ∣ A := (Nat.dvd_factorial (by omega) hhigh).trans (dvd_mul_left _ _)
  have he : A+D+2*j-p = A+d := by dsimp [d,D]; omega
  rw [he]
  exact Nat.not_prime_of_dvd_of_lt (dvd_add hdiv (dvd_refl d)) hlow (by omega)

#print axioms certified_rows
#print axioms arbitrarily_long_missed_blocks
end LocalGoldbach.TranslateCover
