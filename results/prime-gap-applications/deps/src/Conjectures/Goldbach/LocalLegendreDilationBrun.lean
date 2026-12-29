import Conjectures.Goldbach.LocalLegendreDilationFactorCount
import Conjectures.Goldbach.FareyInitialSieveLower

/-! An elementary Bonferroni truncation in one full sine period. Every
divisor term costs at most one. The omitted intersections are counted
absolutely and tilted by a factor of two per prime. -/
noncomputable section
open Finset Real ErdosStraus.RoughEstimates ErdosStraus.BrunHooley
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail

def avoids (P : Finset ℕ) (n : ℕ) : Prop := ∀p∈P, ¬p∣n
open Classical in
def roughSine (a k : ℕ) (P : Finset ℕ) : ℝ :=
  ∑i∈range k, if avoids P (a+i+1) then sin (theta (i+1) k) else 0

private def hit (n p : ℕ) : ℝ := if p∣n then 1 else 0
private def modulus (S : Finset ℕ) := ∏p∈S,p

private theorem indicator (P : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
    (∏p∈P,if f p then (1:ℝ) else 0)=if ∀p∈P,f p then 1 else 0 := by
  by_cases h : ∀p∈P,f p
  · rw [ite_eq_left h]; exact prod_eq_one fun p hp => ite_eq_left (h p hp)
  · rw [ite_eq_right h]; push Not at h
    obtain ⟨p,hp,neg⟩ := h
    exact prod_eq_zero hp (ite_eq_right neg)

private theorem intersection {S : Finset ℕ} (pr : ∀p∈S,p.Prime) (n : ℕ) :
    (∏p∈S,hit n p)=if modulus S∣n then 1 else 0 := by
  simp only [hit,indicator]
  have eqn : (∀p∈S,p∣n) ↔ modulus S∣n := ⟨prod_primes_dvd n (fun p h => (pr p h).prime),
    fun dv p h => (dvd_prod_of_mem (fun x : ℕ => x) h).trans dv⟩
  simp only [eqn]

private theorem support {P : Finset ℕ} {z : ℕ} (zp : 1≤z) (pr : ∀p∈P,p.Prime)
    (bound : ∀p∈P,p≤z) (j : ℕ) : (smallSubsets P j).card ≤ z^j := by
  have primes {S : Finset ℕ} (hs : S∈smallSubsets P j) (p : ℕ) (hp : p∈S) :=
    pr p ((mem_powerset.mp (mem_filter.mp hs).1) hp)
  apply le_trans (b:= (Icc 1 (z^j)).card) _ (by simp)
  apply card_le_card_of_injOn modulus
  · intro S hs
    have lim : modulus S≤z^S.card := by
      simpa [modulus] using (prod_le_prod (s:=S) (f:=fun p : ℕ => p) (g:=fun _ => z)
        (fun p hp => bound p ((mem_powerset.mp (mem_filter.mp hs).1) hp)))
    exact mem_Icc.mpr ⟨prod_pos (fun p hp => (primes hs p hp).pos),lim.trans (Nat.pow_le_pow_right zp (mem_filter.mp hs).2)⟩
  · intro S hs T ht eqn
    simpa only [modulus,Nat.primeFactors_prod (primes hs),Nat.primeFactors_prod (primes ht)] using congrArg Nat.primeFactors eqn

private theorem rank_mass (P : Finset ℕ) (r : ℕ) :
    (∑S∈P.powersetCard r,1/(modulus S:ℝ)) ≤ (∏p∈P,(1+2/(p:ℝ)))/(2:ℝ)^r := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [sum_mul,prod_one_add]
  calc (∑S∈P.powersetCard r,1/(modulus S:ℝ)*2^r)=∑S∈P.powersetCard r,∏p∈S,2/(p:ℝ) := by
        apply sum_congr rfl; intro S hs
        rw [←(mem_powersetCard.mp hs).2,prod_div_distrib,prod_const]
        simp [modulus,div_eq_mul_inv,mul_comm]
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1)
            (fun S _ _ => prod_nonneg (fun p _ => by positivity))

theorem finite_rough_bound {P : Finset ℕ} {z : ℕ} (zp : 1≤z) (pr : ∀p∈P,p.Prime)
    (bound : ∀p∈P,p≤z) (a k j : ℕ) :
    |roughSine a k P| ≤ (z:ℝ)^j+z^(j+1)+k*((∏p∈P,(1+2/(p:ℝ)))/(2:ℝ)^(j+1)) := by
  classical
  let x (i : ℕ) := a+i+1
  let y (i : ℕ) := sin (theta (i+1) k)
  let R (i : ℕ) : ℝ := if avoids P (x i) then 1 else 0
  let T (i : ℕ) := truncation P (hit (x i)) j
  let E (i : ℕ) := elementary P (hit (x i)) (j+1)
  have point (i : ℕ) : |R i*y i-T i*y i|≤E i := by
    have b := bonferroni P (hit (x i)) (fun p _ => by unfold hit; split <;> norm_num) j
    have keep : (∏p∈P,(1-hit (x i) p))=R i := by
      by_cases h : avoids P (x i)
      · rw [show R i=1 by simp [R,h]]; apply prod_eq_one; intro p hp
        simp [hit,h p hp]
      · rw [show R i=0 by simp [R,h]]
        unfold avoids at h; push Not at h; obtain ⟨p,hp,dv⟩ := h
        exact prod_eq_zero hp (by simp [hit,dv])
    rw [keep] at b; change 0≤(-1:ℝ)^j*(T i-R i) ∧ _≤E i at b
    have eqn := abs_of_nonneg b.1
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_sub_comm] at eqn
    rw [←sub_mul,abs_mul]
    simpa using mul_le_mul (eqn.trans_le b.2) (abs_sin_le_one (theta (i+1) k)) (abs_nonneg _) (b.1.trans b.2)
  let A := smallSubsets P j
  let B := P.powersetCard (j+1)
  have expand : (∑i∈range k,T i*y i) = ∑S∈A,(-1:ℝ)^S.card*divisorSine a k (modulus S) := by
    dsimp only [T]; simp_rw [truncation_eq_smallSubsets,sum_mul]; rw [sum_comm]
    apply sum_congr rfl; intro S hs
    have sub := mem_powerset.mp (mem_filter.mp hs).1
    simp_rw [intersection (fun p h => pr p (sub h))]
    rw [divisorSine,mul_sum]; apply sum_congr rfl; intro i _
    by_cases dv : modulus S∣a+i+1 <;> simp [x,y,dv]
  have poly : |∑i∈range k,T i*y i| ≤ (z:ℝ)^j := by
    rw [expand]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (show (∑_S∈A,(1:ℝ))≤(z:ℝ)^j by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast support zp pr bound j)
    apply sum_le_sum; intro S hs
    have sub := mem_powerset.mp (mem_filter.mp hs).1
    change |(-1:ℝ)^S.card * divisorSine a k (modulus S)| ≤ 1
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    apply divisorSine_bound
    exact prod_pos (fun p h => (pr p (sub h)).pos)
  have sumE : (∑i∈range k,E i)≤(z:ℝ)^(j+1)+k*((∏p∈P,(1+2/(p:ℝ)))/(2:ℝ)^(j+1)) := by
    dsimp only [E,elementary]; rw [sum_comm]
    have each (S : Finset ℕ) (hs : S∈B) :
        (∑i∈range k,∏p∈S,hit (x i) p) ≤ (k:ℝ)/modulus S+1 := by
      have sub := (mem_powersetCard.mp hs).1
      simp_rw [intersection (fun p h => pr p (sub h))]
      exact multiple_upper (prod_pos (fun p h => (pr p (sub h)).pos)) a k
    have count := sum_le_sum each
    have bc : B.card≤z^(j+1) := (card_le_card (t:=smallSubsets P (j+1)) (fun S h =>
      mem_filter.mpr ⟨mem_powerset.mpr (mem_powersetCard.mp h).1,(mem_powersetCard.mp h).2.le⟩)).trans (support zp pr bound _)
    have cap := mul_le_mul_of_nonneg_left (rank_mass P (j+1)) (Nat.cast_nonneg (α:=ℝ) k)
    simp only [div_eq_mul_inv,one_mul] at cap count
    rw [mul_sum] at cap
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at count
    have br : (B.card:ℝ)≤(z:ℝ)^(j+1) := by exact_mod_cast bc
    change (∑S∈B,((k:ℝ)*(modulus S:ℝ)⁻¹)) ≤ _ at cap
    change (∑S∈B,_) ≤ _
    simp only [div_eq_mul_inv] at *
    linarith only [count,cap,br]
  have err := ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i (_ : i∈range k) => point i))).trans sumE
  have ident : roughSine a k P=(∑i∈range k,R i*y i) := by
    apply sum_congr rfl; intro i _; by_cases h : avoids P (x i) <;> simp [R,x,y] at h ⊢ <;> simp [h]
  rw [sum_sub_distrib,←ident] at err
  have tri := abs_sub_le (roughSine a k P) (∑i∈range k,T i*y i) 0
  simp only [sub_zero] at tri
  linarith only [tri,err,poly]

#print axioms finite_rough_bound
end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail
