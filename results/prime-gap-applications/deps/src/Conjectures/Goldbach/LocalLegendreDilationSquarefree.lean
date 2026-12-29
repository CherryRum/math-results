import Conjectures.Goldbach.LocalLegendreDilationSquareTail

/-! Isolate squarefree integers by Möbius inversion on square divisors.
Short progressions cancel in one sine cycle. Large square-divisor
incidences are sparse by the separation of successive scaled squares. -/
noncomputable section
open Finset Real ArithmeticFunction
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail

private def muR (d : ℕ) : ℝ := moebius d
private def copMask (n W : ℕ) : ℝ := if n.Coprime W then 1 else 0
private def sqMask (n : ℕ) : ℝ := if Squarefree n then 1 else 0
private def truncated (B n : ℕ) : ℝ := ∑d∈Icc 1 B, if d^2∣n then muR d else 0

private theorem mu_unit (d : ℕ) : |muR d|≤1 := by unfold muR; exact_mod_cast (abs_moebius_le_one (n:=d))

private theorem sum_mu (n : ℕ) : (∑d∈n.divisors,muR d)=if n=1 then 1 else 0 := by
  have val : (∑d∈n.divisors,moebius d) = if n=1 then (1:ℤ) else 0 := by
    rw [←ArithmeticFunction.coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  simpa [muR,Int.cast_ite] using congrArg (fun t : ℤ => (t:ℝ)) val

private theorem square_inversion (n : ℕ) : (∑d∈roots n,muR d)=sqMask n := by
  have sf : Nat.floorRoot 2 n=1 ↔ Squarefree n := by
    constructor
    · intro h d dv
      have div := Nat.pow_dvd_iff_dvd_floorRoot.mp (show d^2∣n by simpa only [pow_two] using dv)
      exact isUnit_iff_dvd_one.mpr (h ▸ div)
    · intro h
      exact Nat.isUnit_iff.mp (h _ (by simpa only [pow_two] using (Nat.floorRoot_pow_dvd (a:=n) (n:=2))))
  simp only [roots,sum_mu,sqMask,sf]

private theorem truncation_error {n : ℕ} (np : 0 < n) (B : ℕ) :
    |sqMask n-truncated B n| ≤ (largeRoots n B).card := by
  have same : (Icc 1 B).filter (fun d : ℕ => d^2∣n)=(roots n).filter (· ≤ B) := by
    ext d; simp only [mem_filter,mem_Icc,mem_roots np]
    constructor
    · rintro ⟨⟨_,le⟩,dv⟩; exact ⟨dv,le⟩
    · rintro ⟨dv,le⟩; refine ⟨⟨?_,le⟩,dv⟩
      by_contra! z
      rw [show d=0 by omega] at dv; simp [np.ne'] at dv
  have all := sum_filter_add_sum_filter_not (roots n) (· ≤ B) muR
  simp only [not_le] at all
  rw [←square_inversion,truncated,←sum_filter,same,←all,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,nsmul_eq_mul,mul_one,largeRoots] using
    (sum_le_sum (s:=largeRoots n B) (fun d _ => mu_unit d))

private theorem cop_inversion {W : ℕ} (wp : 0 < W) (n : ℕ) :
    copMask n W=∑e∈W.divisors,if e∣n then muR e else 0 := by
  have same : W.divisors.filter (· ∣ n)=(n.gcd W).divisors := by
    ext d; simp [Nat.mem_divisors,Nat.dvd_gcd_iff,wp.ne',and_comm,Nat.gcd_ne_zero_right wp.ne']
  rw [←sum_filter,same,sum_mu]; rfl

def squarefreeSine (a k W : ℕ) : ℝ :=
  ∑i∈range k, copMask (a+i+1) W*sqMask (a+i+1)*sin (theta (i+1) k)

private theorem truncated_bound (a k B : ℕ) {W : ℕ} (wp : 0 < W) :
    |∑i∈range k,copMask (a+i+1) W*truncated B (a+i+1)*sin (theta (i+1) k)|
      ≤ (B:ℝ)*W.divisors.card := by
  let I (i d e : ℕ) := (if (d^2).lcm e∣a+i+1 then sin (theta (i+1) k) else 0)
  have entry (i : ℕ) : copMask (a+i+1) W*truncated B (a+i+1)*sin (theta (i+1) k)=
     ∑d∈Icc 1 B,∑e∈W.divisors, muR d*muR e*I i d e := by
    rw [cop_inversion wp,truncated,mul_sum,sum_mul]; apply sum_congr rfl; intro d _
    rw [sum_mul,sum_mul]; apply sum_congr rfl; intro e _
    by_cases dv : d^2∣a+i+1 <;> by_cases ev : e∣a+i+1 <;>
      simp [dv,ev,I,Nat.lcm_dvd_iff,mul_comm]
  have exchange : (∑i∈range k,∑d∈Icc 1 B,∑e∈W.divisors,muR d*muR e*I i d e)=
      ∑d∈Icc 1 B,∑e∈W.divisors,muR d*muR e*divisorSine a k ((d^2).lcm e) := by
    rw [sum_comm]; apply sum_congr rfl; intro d _; rw [sum_comm]
    simp only [I,divisorSine,mul_sum]
  simp_rw [entry]; rw [exchange]
  apply (abs_sum_le_sum_abs _ _).trans
  have one (d : ℕ) (hd : d∈Icc 1 B) (e : ℕ) (he : e∈W.divisors) :
      |muR d*muR e*divisorSine a k ((d^2).lcm e)|≤1 := by
    have dp := (mem_Icc.mp hd).1
    have ep := Nat.pos_of_mem_divisors he
    rw [abs_mul,abs_mul]
    have c := mul_le_mul (mu_unit d) (mu_unit e) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa using mul_le_mul c (divisorSine_bound a k (Nat.lcm_pos (by positivity) ep)) (abs_nonneg _) (by norm_num : (0:ℝ)≤1*1)
  have block (d : ℕ) (hd : d∈Icc 1 B) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (one d hd))
  simpa using sum_le_sum block

theorem squarefree_bound {N k B W : ℕ} (np : 0 < N) (wp : 0 < W) (cut : N^2+k≤B^3) :
    |squarefreeSine (N^2) k W| ≤ (B:ℝ)*(W.divisors.card+ (k/N:ℕ)+1) := by
  let a := N^2
  let F (i : ℕ) := copMask (a+i+1) W*truncated B (a+i+1)*sin (theta (i+1) k)
  let G (i : ℕ) := copMask (a+i+1) W*sqMask (a+i+1)*sin (theta (i+1) k)
  have dif (i : ℕ) (_ : i∈range k) : |G i-F i|≤(largeRoots (a+i+1) B).card := by
    have eqn : G i-F i=copMask (a+i+1) W*(sqMask (a+i+1)-truncated B (a+i+1))*sin (theta (i+1) k) := by
      dsimp only [G,F]; ring
    rw [eqn,abs_mul,abs_mul]
    have mask : |copMask (a+i+1) W|≤1 := by unfold copMask; split <;> norm_num
    have v := mul_le_mul mask (truncation_error (by omega : 0<a+i+1) B) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    simpa using mul_le_mul v (abs_sin_le_one _) (abs_nonneg _) (by positivity)
  have all := (abs_sum_le_sum_abs _ _).trans (sum_le_sum dif)
  have count : (∑i∈range k,((largeRoots (a+i+1) B).card:ℝ)) ≤ (B:ℝ)*((k/N:ℕ)+1) := by
    exact_mod_cast incidence_bound np cut
  have low := truncated_bound a k B wp
  change |∑i∈range k,F i|≤_ at low
  change |∑i∈range k,G i|≤_
  have tri := abs_add_le (∑i∈range k,(G i-F i)) (∑i∈range k,F i)
  rw [sum_sub_distrib,sub_add_cancel] at tri
  rw [sum_sub_distrib] at all
  nlinarith only [all,count,low,tri]

#print axioms squarefree_bound
def distinctCompositeSine (a k W : ℕ) : ℝ :=
  ∑i∈range k, if (a+i+1).Coprime W ∧ Squarefree (a+i+1) ∧ ¬(a+i+1).Prime then
    sin (theta (i+1) k) else 0

theorem distinct_difference_of {a k W : ℕ}
    (clean : ∀ i∈range k, (a+i+1).Prime → (a+i+1).Coprime W) :
    distinctCompositeSine a k W-sine a k=squarefreeSine a k W := by
  rw [distinctCompositeSine,sine,squarefreeSine,←sum_sub_distrib]
  apply sum_congr rfl; intro i hi
  rw [show a+(i+1)=a+i+1 by omega]
  by_cases pr : (a+i+1).Prime
  · have cop := clean i hi pr
    simp [pr,cop,pr.squarefree,copMask,sqMask]
  · by_cases cop : (a+i+1).Coprime W <;> by_cases sf : Squarefree (a+i+1) <;> simp [pr,cop,sf,copMask,sqMask]

theorem distinct_difference {a W : ℕ} (wp : 0 < W) (wa : W≤a) (k : ℕ) :
    distinctCompositeSine a k W-sine a k=squarefreeSine a k W := by
  apply distinct_difference_of
  intro i _ pr
  exact pr.coprime_iff_not_dvd.mpr (show ¬a+i+1∣W from fun dv => by have := Nat.le_of_dvd wp dv; omega)

#print axioms distinct_difference

end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail
