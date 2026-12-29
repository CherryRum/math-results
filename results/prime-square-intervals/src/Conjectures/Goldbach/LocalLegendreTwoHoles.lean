module

public import Conjectures.Goldbach.LocalLegendrePolynomialTrace

@[expose] public section
namespace LocalLegendre.TwoHoles
open Finset Polynomial PolynomialTrace

/-- The square factors delete the residues 1 and 4 from the quadratic character. -/
noncomputable def holes : ℤ[X] := X*(X-1)^2*(X-4)^2
def signal (m : ℕ) : ℤ := ∑ x∈range m, jacobiSym ((x:ℤ)*(x-1:ℤ)^2*(x-4:ℤ)^2) m

theorem trace_holes (m : ℕ) : trace holes m=signal m := by
  simp [signal,trace,term,holes]

private theorem local_value {q : ℕ} [Fact q.Prime] (size : 3<q) (k : ℕ) :
    localSum holes q (k+1) = if Odd (k+1) then -2 else (q:ℤ)-3 := by
  classical
  have nz : (4:ZMod q)≠0 := by
    apply (ZMod.natCast_eq_zero_iff 4 q).not.mpr
    intro d
    have := Nat.le_of_dvd (by decide : 0<4) d
    have pp : q.Prime := Fact.out
    have e : q=4 := by omega
    exact (by decide : ¬Nat.Prime 4) (e ▸ pp)
  have diff : (4:ZMod q)≠1 := by
    intro eq
    have h : (3:ZMod q)=0 := by linear_combination eq
    have d := (ZMod.natCast_eq_zero_iff 3 q).mp h
    exact (Nat.le_of_dvd (by decide : 0<3) d).not_gt size
  have ch4 : quadraticChar (ZMod q) 4=1 := by
    have nz2 : (2:ZMod q)≠0 := by intro z; apply nz; linear_combination 2*z
    rw [show (4:ZMod q)=2^2 by norm_num]
    exact quadraticChar_sq_one' nz2
  let χ := quadraticChar (ZMod q)
  have sample (x : ZMod q) : term holes q x.val^(k+1) =
      χ x^(k+1) - (if x=1 then 1 else 0) - (if x=4 then 1 else 0) := by
    simp only [term,holes,eval_mul,eval_pow,eval_sub,eval_X,eval_one,eval_ofNat]
    rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym]
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp only [χ]
    by_cases e : x=1
    · subst x; simp [Ne.symm diff]
    by_cases d : x=4
    · subst x; simp [diff,ch4]
    simp [e,d,map_mul,quadraticChar_sq_one' (sub_ne_zero.mpr e),
      quadraticChar_sq_one' (sub_ne_zero.mpr d)]
  rw [localSum,field_sum]
  simp_rw [sample,sum_sub_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true]
  by_cases o : Odd (k+1)
  · rw [ite_eq_left o]
    have same (x : ZMod q) : χ x^(k+1)=χ x := by
      by_cases z : x=0
      · simp [z,χ]
      rcases quadraticChar_dichotomy z with e|e <;> simp [χ,e,o.neg_one_pow]
    simp_rw [same]
    rw [show ∑ x : ZMod q, χ x=0 from quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)]
    norm_num
  · rw [ite_eq_right o]
    have ev := Nat.not_odd_iff_even.mp o
    have same (x : ZMod q) : χ x^(k+1)=1-(if x=0 then 1 else 0) := by
      by_cases z : x=0
      · simp [z,χ]
      rcases quadraticChar_dichotomy z with e|e <;> simp [χ,e,z,ev.neg_one_pow]
    simp_rw [same,sum_sub_distrib]
    simp
    ring

theorem prime_power {q : ℕ} [Fact q.Prime] (size : 3<q) (k : ℕ) :
    signal (q^(k+1))=(q:ℤ)^k*(if Odd (k+1) then -2 else (q:ℤ)-3) := by
  rw [←trace_holes,prime_power_trace,local_value size]

theorem classify {m : ℕ} (large : 1<m) (cop : m.Coprime 6) :
    2∣signal m ∧ (m.Prime ↔ signal m= -2) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow q e pp ep =>
    cases e with
    | zero => omega
    | succ k =>
      let _ : Fact q.Prime := ⟨pp⟩
      have qc : q.Coprime 6 := cop.coprime_dvd_left (dvd_pow_self q (by omega : k+1≠0))
      have big : 3<q := by
        by_contra! low
        have hp := pp.two_le
        have alts : q=2 ∨ q=3 := by omega
        rcases alts with rfl|rfl
        · exact (by decide : ¬Nat.Coprime 2 6) qc
        · exact (by decide : ¬Nat.Coprime 3 6) qc
      have odd := pp.eq_two_or_odd.resolve_left (by omega)
      rw [prime_power big]
      refine ⟨dvd_mul_of_dvd_right (by split <;> omega) _,?_⟩
      cases k with
      | zero => simp [pp]
      | succ k =>
        rw [iff_false_left (Nat.Prime.not_prime_pow (by omega))]
        intro eq
        have dv : (q:ℤ)∣(-2:ℤ) := eq ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : k+1≠0)) _
        have small := Int.natAbs_dvd_natAbs.mpr dv
        change q∣2 at small
        have := Nat.le_of_dvd (by decide : 0<2) small
        omega
  | coprime a b ha hb rel ia ib =>
    have va := ia ha (cop.coprime_dvd_left (dvd_mul_right a b))
    have vb := ib hb (cop.coprime_dvd_left (dvd_mul_left b a))
    obtain ⟨u,hu⟩ := va.1
    obtain ⟨v,hv⟩ := vb.1
    rw [←trace_holes,mul_trace holes (by omega) (by omega) rel]
    rw [trace_holes,trace_holes]
    change 2∣signal a*signal b ∧ ((a*b).Prime ↔ signal a*signal b= -2)
    rw [hu,hv,iff_false_left (Nat.not_prime_mul (by omega) (by omega))]
    refine ⟨dvd_mul_of_dvd_left (dvd_mul_right ..) _,?_⟩
    intro eq
    have : 4*(u*v)= -2 := by linarith only [show (2*u)*(2*v)=4*(u*v) by ring,eq]
    omega

/-- One signed amplitude recognizes both odd residue classes modulo four. -/
theorem prime_iff {m : ℕ} (large : 1<m) (cop : m.Coprime 6) :
    m.Prime ↔ signal m= -2 := (classify large cop).2

#print axioms prime_power
#print axioms prime_iff
end LocalLegendre.TwoHoles
