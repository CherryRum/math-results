import Conjectures.Goldbach.LocalLegendreDilationRoughScale

/-! After removing all small prime factors, count the remaining repeated
prime factors without imposing a divisor-count budget on the primorial. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail

def sievingPrimes (z : ℕ) := (Icc 1 z).filter Nat.Prime
open Classical in
def repeated (N k z : ℕ) := (range k).filter fun i =>
  avoids (sievingPrimes z) (N^2+i+1) ∧ ¬Squarefree (N^2+i+1)

private theorem inv_tail {z : ℕ} (zp : 0<z) (B : ℕ) :
    (∑d∈Ioc z B,1/(d:ℝ)^2)≤1/(z:ℝ) := by
  by_cases ord : z≤B
  · have eqn (t : ℕ) (ht : z≤t) :
        (∑d∈Ioc z t,(1/((d-1:ℕ):ℝ)-1/(d:ℝ)))=1/(z:ℝ)-1/t := by
      induction t,ht using Nat.le_induction with
      | base => simp
      | succ t ht ih => rw [sum_Ioc_succ_top ht,ih]; simp only [Nat.add_sub_cancel]; ring
    refine le_trans (sum_le_sum (g:=fun d => 1/((d-1:ℕ):ℝ)-1/(d:ℝ)) ?_)
      ((eqn B ord).le.trans (sub_le_self _ (by positivity)))
    intro d hd
    have dd := (mem_Ioc.mp hd).1
    have big : (1:ℝ)<d := by exact_mod_cast (show 1<d by omega)
    rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
    field_simp; nlinarith
  · rw [Ioc_eq_empty (by omega),sum_empty]; positivity

theorem repeated_split {N k z B : ℕ} (np : 0<N) (zp : 0<z) (cut : N^2+k≤B^3) :
    ((repeated N k z).card:ℝ) ≤ k/z+B+(B:ℝ)*((k/N:ℕ)+1) := by
  classical
  let D := Ioc z B
  let A (i d : ℕ) : ℝ := if d^2∣N^2+i+1 then 1 else 0
  have point (i : ℕ) (hi : i∈range k) :
      (if i∈repeated N k z then (1:ℝ) else 0) ≤
        (∑d∈D,A i d)+(largeRoots (N^2+i+1) B).card := by
    have nonneg (d : ℕ) : 0≤A i d := by unfold A; split <;> norm_num
    by_cases h : i∈repeated N k z
    · obtain ⟨_,surv,ns⟩ := mem_filter.mp h
      rw [Nat.squarefree_iff_prime_squarefree] at ns
      push Not at ns
      obtain ⟨p,pr,dv⟩ := ns
      have dvd : p^2∣N^2+i+1 := by simpa [pow_two] using dv
      have above : z<p := by
        by_contra! small
        exact surv p (mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,small⟩,pr⟩) ((dvd_mul_right p p).trans dv)
      rw [ite_eq_left h]
      by_cases mid : p≤B
      · have one := single_le_sum (fun d (_ : d∈D) => nonneg d) (mem_Ioc.mpr ⟨above,mid⟩ : p∈D)
        rw [show A i p=1 by simp [A,dvd]] at one
        exact one.trans (le_add_of_nonneg_right (by positivity))
      · have rt : p∈largeRoots (N^2+i+1) B :=
          mem_filter.mpr ⟨(mem_roots (by omega)).mpr dvd,by omega⟩
        have card : (1:ℝ) ≤ (largeRoots (N^2+i+1) B).card := by
          exact_mod_cast card_pos.mpr ⟨p,rt⟩
        exact card.trans (le_add_of_nonneg_left (sum_nonneg (fun d _ => nonneg d)))
    · rw [ite_eq_right h]; exact add_nonneg (sum_nonneg (fun d _ => nonneg d)) (by positivity)
  have total := sum_le_sum point
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_comm (s:=range k) (t:=D)] at total
  have eqn : (range k).filter (·∈repeated N k z)=repeated N k z := by
    ext i; simp only [mem_filter]; exact and_iff_right_of_imp (fun h => (mem_filter.mp h).1)
  rw [eqn] at total
  have cap (d : ℕ) (hd : d∈D) : (∑i∈range k,A i d) ≤ k/(d:ℝ)^2+1 := by
    have dp : 0<d := zp.trans (mem_Ioc.mp hd).1
    simpa only [A,Nat.cast_pow] using multiple_upper (show 0<d^2 by positivity) (N^2) k
  have low := sum_le_sum cap
  simp only [div_eq_mul_inv] at low
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one] at low
  have sum := inv_tail zp B
  change (∑d∈D,1/(d:ℝ)^2)≤_ at sum
  simp only [one_div] at sum
  have mul := mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α:=ℝ) k)
  have sz : (D.card:ℝ)≤B := by exact_mod_cast (show D.card≤B by simp [D])
  have ct := incidence_bound np cut
  have big : (∑i∈range k,((largeRoots (N^2+i+1) B).card:ℝ)) ≤ (B:ℝ)*((k/N:ℕ)+1) := by exact_mod_cast ct
  linarith only [total,low,mul,sz,big,show (k:ℝ)*(z:ℝ)⁻¹=k/z by ring]

theorem repeated_bound {N k z : ℕ} (zp : 0<z) (room : 2*z^3≤N) (nk : N≤k) (kk : k≤N^2) :
    ((repeated N k z).card:ℝ) ≤ 7*k/z := by
  have zn : z≤N := (Nat.le_self_pow (by decide : 3≠0) z).trans (by omega)
  have np := zp.trans_le zn
  let B := N/z+1
  have cov := (Nat.lt_mul_div_succ N zp).le
  change N≤z*B at cov
  have cut : N^2+k≤B^3 := by
    suffices h : z^3*(N^2+k)≤z^3*B^3 from Nat.le_of_mul_le_mul_left h (by positivity)
    calc z^3*(N^2+k) ≤ z^3*(N^2+N^2) := by gcongr
         _ = (2*z^3)*N^2 := by ring
         _ ≤ N*N^2 := Nat.mul_le_mul_right _ room
         _ ≤ z^3*B^3 := by
           rw [←mul_pow,show N*N^2=N^3 by ring]
           exact Nat.pow_le_pow_left cov 3
  have zr : 0<(z:ℝ) := Nat.cast_pos.mpr zp
  have nr : 0<(N:ℝ) := Nat.cast_pos.mpr np
  have br : (B:ℝ)*z≤2*N := by
    dsimp [B]; push_cast
    have v : ((N/z:ℕ):ℝ)*z≤N := by exact_mod_cast Nat.div_mul_le_self N z
    have v' : (z:ℝ)≤N := by exact_mod_cast zn
    linarith only [v,v']
  have fr : ((k/N:ℕ):ℝ)*N≤k := by exact_mod_cast Nat.div_mul_le_self k N
  have kr : (N:ℝ)≤k := by exact_mod_cast nk
  apply (le_div_iff₀ zr).mpr
  have h := mul_le_mul_of_nonneg_right (repeated_split np zp cut) zr.le
  have h' := mul_le_mul_of_nonneg_right br (show 0≤((k/N:ℕ):ℝ)+1 by positivity)
  rw [add_mul,add_mul,div_mul_cancel₀ _ zr.ne'] at h
  linarith only [h,h',br,fr,kr]

#print axioms repeated_split
#print axioms repeated_bound
end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail
