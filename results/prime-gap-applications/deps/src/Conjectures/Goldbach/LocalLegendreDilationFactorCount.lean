import Conjectures.Goldbach.LocalLegendreDilationDistinctRoute
import Mathlib.NumberTheory.Harmonic.Bounds

/-! An absolute bound, before taking a signed sum, for integers with many
distinct prime factors in every candidate window. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail

private theorem two_pow_omega_le {n : ℕ} (np : 0 < n) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  have eqn := Nat.sum_divisors_filter_squarefree (f:=fun _ => (1:ℕ)) np.ne'
  simp only [sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.factors_eq] at eqn
  change (n.divisors.filter Squarefree).card=2^n.primeFactors.card at eqn
  rw [←eqn]; exact card_filter_le ..

private theorem short_divisors {n D : ℕ} (np : 0 < n) (cap : n≤D^2) :
    (n.divisors.card:ℝ) ≤ 2*∑d∈Icc 1 D,if d∣n then (1:ℝ) else 0 := by
  let f (d : ℕ) := if d≤D then (1:ℝ) else 0
  have each (d : ℕ) (hd : d∈n.divisors) : (1:ℝ)≤f d+f (n/d) := by
    have prod := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    by_cases h : d≤D
    · by_cases h' : n/d≤D <;> simp [f,h,h']
    · have small : n/d≤D := by
        by_contra! large
        have bound := Nat.mul_le_mul (Nat.succ_le_of_lt large) (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
        nlinarith only [bound,prod,cap]
      simp [f,h,small]
  have total := sum_le_sum each
  rw [sum_add_distrib,Nat.sum_div_divisors] at total
  simp only [sum_const,nsmul_eq_mul,mul_one] at total
  have equal : n.divisors.filter (· ≤ D)=(Icc 1 D).filter (· ∣ n) := by
    ext d; simp only [mem_filter,Nat.mem_divisors,mem_Icc]
    constructor
    · rintro ⟨⟨dv,_⟩,h⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos dv np,h⟩,dv⟩
    · rintro ⟨⟨_,h⟩,dv⟩; exact ⟨⟨dv,np.ne'⟩,h⟩
  unfold f at total
  rw [←sum_filter,equal,sum_filter] at total
  linarith only [total]

theorem multiple_upper {d : ℕ} (dp : 0 < d) (a k : ℕ) :
    (∑i∈range k,if d∣a+i+1 then (1:ℝ) else 0) ≤ k/d+1 := by
  let f (i : ℕ) := if d∣i+1 then (1:ℝ) else 0
  have initialSum (n : ℕ) : (∑i∈range n,f i)=(n/d:ℕ) := by
    dsimp only [f]; rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.card_multiples]
  have add := sum_range_add f a k
  rw [initialSum,initialSum] at add
  change _=(a/d:ℕ)+∑i∈range k,if d∣a+i+1 then (1:ℝ) else 0 at add
  have dr : 0<(d:ℝ) := by exact_mod_cast dp
  have lower : (a:ℝ)<((a/d:ℕ)+1)*(d:ℝ) := by exact_mod_cast (by simpa only [Nat.mul_comm d] using Nat.lt_mul_div_succ a dp)
  have upper : (( (a+k)/d:ℕ):ℝ)*d≤a+k := by exact_mod_cast Nat.div_mul_le_self (a+k) d
  rw [show (k:ℝ)/d+1=((k:ℝ)+d)/d by field_simp,le_div_iff₀ dr]
  nlinarith only [lower,upper,congrArg (fun t:ℝ => t*d) add]

def manyFactors (N k J : ℕ) := (range k).filter fun i => J≤(N^2+i+1).primeFactors.card

theorem count_many_factors {N k : ℕ} (kk : k≤N^2) (J : ℕ) :
    (2:ℝ)^J*(manyFactors N k J).card ≤ 2*((k:ℝ)*(1+log (2*N:ℕ))+2*N) := by
  let a := N^2
  let D := 2*N
  have each (i : ℕ) (hi : i∈range k) :
      (if J≤(a+i+1).primeFactors.card then (2:ℝ)^J else 0) ≤
        2*∑d∈Icc 1 D,if d∣a+i+1 then (1:ℝ) else 0 := by
    have pos : 0<a+i+1 := by omega
    have cap : a+i+1≤D^2 := by dsimp [a,D]; nlinarith only [mem_range.mp hi,kk,Nat.zero_le (N^2)]
    split
    · rename_i h
      have v := (Nat.pow_le_pow_right (by decide : 0<2) h).trans (two_pow_omega_le pos)
      exact (show (2:ℝ)^J≤((a+i+1).divisors.card:ℝ) by exact_mod_cast v).trans (short_divisors pos cap)
    · positivity
  have total := sum_le_sum each
  rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_sum,sum_comm] at total
  have cap := sum_le_sum (fun d (hd : d∈Icc 1 D) => multiple_upper (mem_Icc.mp hd).1 a k)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at cap
  have harm := harmonic_le_one_add_log D
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at harm
  simp_rw [div_eq_mul_inv] at cap
  rw [←mul_sum] at cap
  have all := (total.trans (mul_le_mul_of_nonneg_left cap (by norm_num))).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left harm (Nat.cast_nonneg k)) _) (by norm_num))
  rw [mul_comm ((2:ℝ)^J)]
  simpa [a,D,manyFactors] using all

#print axioms count_many_factors
def factorCut (N : ℕ) := Nat.clog 2 ⌈4096*(log (N:ℝ))^3⌉₊

theorem cut_count {N k : ℕ} (hn : 2≤N) (lg : 4≤log (N:ℝ)) (nk : N≤k) (kk : k≤N^2) :
    ((manyFactors N k (factorCut N)).card:ℝ) ≤ k/(1024*(log N)^2) := by
  have np : 0 < N := by omega
  have lp : 0<log (N:ℝ) := by linarith only [lg]
  have ceil := Nat.le_ceil (4096*(log (N:ℝ))^3)
  have raw : ⌈4096*(log (N:ℝ))^(3:ℕ)⌉₊ ≤ 2^(factorCut N) := Nat.le_pow_clog (by decide : 1<2) _
  have cut : 4096*(log (N:ℝ))^3≤(2:ℝ)^(factorCut N) := ceil.trans (by exact_mod_cast raw)
  have b := count_many_factors kk (factorCut N)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by exact_mod_cast np.ne')] at b
  have budget : 2*((k:ℝ)*(1+(log 2+log N))+2*N)≤4*k*log N := by
    have arg : 1+(log 2+log (N:ℝ))+2 ≤ 2*log N := by linarith only [lg,log_two_lt_d9]
    have rn : (N:ℝ)≤k := by exact_mod_cast nk
    nlinarith only [mul_le_mul_of_nonneg_left arg (Nat.cast_nonneg (α:=ℝ) k),rn]
  have v := (mul_le_mul_of_nonneg_right cut (Nat.cast_nonneg (α:=ℝ) (manyFactors N k (factorCut N)).card)).trans (b.trans budget)
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_left₀ (show 0<4*log (N:ℝ) by positivity)).mp
  linarith only [v]

/-- Remove large-factor-count entries before taking any signed sum. -/
def fewSine (N k W : ℕ) : ℝ :=
  ∑i∈range k, if (N^2+i+1).Coprime W ∧ Squarefree (N^2+i+1) ∧ ¬(N^2+i+1).Prime ∧
      (N^2+i+1).primeFactors.card<factorCut N then sin (theta (i+1) k) else 0

theorem few_error {N k : ℕ} (hn : 2≤N) (lg : 4≤log (N:ℝ)) (nk : N≤k) (kk : k≤N^2) (W : ℕ) :
    |distinctCompositeSine (N^2) k W-fewSine N k W|≤k/(1024*(log N)^2) := by
  rw [distinctCompositeSine,fewSine,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (cut_count hn lg nk kk)
  rw [manyFactors,←mul_one (((range k).filter _).card:ℝ),←nsmul_eq_mul,←sum_const, sum_filter]
  apply sum_le_sum; intro i _
  by_cases ok : (N^2+i+1).Coprime W ∧ Squarefree (N^2+i+1) ∧ ¬(N^2+i+1).Prime
  · obtain ⟨a,b,c⟩ := ok
    by_cases high : factorCut N≤(N^2+i+1).primeFactors.card
    · have main : (N^2+i+1).Coprime W ∧ Squarefree (N^2+i+1) ∧ ¬(N^2+i+1).Prime := ⟨a,b,c⟩
      have miss : ¬((N^2+i+1).Coprime W ∧ Squarefree (N^2+i+1) ∧ ¬(N^2+i+1).Prime ∧ (N^2+i+1).primeFactors.card<factorCut N) := fun h => (not_lt.mpr high) h.2.2.2
      rw [ite_eq_left main,ite_eq_right miss,ite_eq_left high,sub_zero]; exact abs_sin_le_one _
    · simp [a,b,c,high,Nat.lt_of_not_ge high]
  · by_cases high : factorCut N≤(N^2+i+1).primeFactors.card <;> simp [and_assoc] at ok ⊢ <;> grind

#print axioms cut_count
#print axioms few_error

end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail
