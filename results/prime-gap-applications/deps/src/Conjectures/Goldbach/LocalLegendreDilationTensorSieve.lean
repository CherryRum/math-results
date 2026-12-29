import AnalyticNumberTheory.SieveMethods.SelbergSieve

/-! Independent Selberg squares on the two coordinates of a finite
collection of lattice pairs. The rectangle discrepancy is multiplied by
at most z^4; the main term gets two logarithmic savings. -/
noncomputable section
open Finset Real AnalyticNumberTheory.SieveMethods
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail.Panel

abbrev Lattice := (Σ _ : ℕ, ℕ)
def divCount (S : Finset Lattice) (d e : ℕ) := (S.filter fun t => d∣t.1 ∧ e∣t.2).card
def primePairs (S : Finset Lattice) (z : ℕ) := S.filter fun t => z<t.1 ∧ t.1.Prime ∧ z<t.2 ∧ t.2.Prime

private def detector (D : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  (∑d∈D,if d∣n then w d else 0)^2
private def modPair (a : ℕ×ℕ) := a.1.lcm a.2
private def weight (w : ℕ → ℝ) (a : ℕ×ℕ) := w a.1*w a.2

private theorem expand (D : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :
    detector D w n=∑a∈D ×ˢ D,if modPair a∣n then weight w a else 0 := by
  rw [detector,pow_two,sum_mul_sum,sum_product]
  apply sum_congr rfl; intro d _
  apply sum_congr rfl; intro e _
  simp only [modPair,weight,Nat.lcm_dvd_iff]
  by_cases h : d∣n <;> by_cases k : e∣n <;> simp [h,k]

private theorem expansion (S : Finset Lattice) (D : Finset ℕ) (w : ℕ → ℝ) :
    (∑t∈S,detector D w t.1*detector D w t.2)=
    ∑a∈D ×ˢ D,∑b∈D ×ˢ D,weight w a*weight w b*(divCount S (modPair a) (modPair b)) := by
  let T := D ×ˢ D
  simp_rw [expand,sum_mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro a _
  rw [sum_comm]; apply sum_congr rfl; intro b _
  rw [divCount,←mul_one ((((S.filter _).card):ℝ)),←nsmul_eq_mul,←sum_const,sum_filter,mul_sum]
  apply sum_congr rfl; intro t _
  by_cases l : modPair a∣t.1 <;> by_cases r : modPair b∣t.2 <;> simp [l,r]

private theorem detector_prime {D : Finset ℕ} {w : ℕ → ℝ} {n z : ℕ}
    (unit : 1∈D) (w1 : w 1=1) (bound : ∀d∈D,d≤z) (big : z<n) (p : n.Prime) : detector D w n=1 := by
  unfold detector
  rw [sum_eq_single_of_mem 1 unit]
  · simp [w1]
  · intro d hd ne
    have no : ¬d∣n := by
      intro h
      rcases (Nat.dvd_prime p).mp h with eq|eq
      · exact ne eq
      · have := bound d hd; omega
    simp [no]

private theorem tensor_bound {S : Finset Lattice} {D : Finset ℕ} {w : ℕ → ℝ} {M E : ℝ} {z : ℕ}
    (unit : 1∈D) (w1 : w 1=1) (bound : ∀d∈D,d≤z) (wc : ∀d∈D,|w d|≤1)
    (dist : ∀a∈D ×ˢ D,∀b∈D ×ˢ D,
      |(divCount S (modPair a) (modPair b):ℝ)-M/((modPair a:ℝ)*(modPair b))|≤E) :
    ((primePairs S z).card:ℝ) ≤
      M*(∑a∈D ×ˢ D,weight w a/(modPair a))^2+(D.card:ℝ)^4*E := by
  let T := D ×ˢ D
  let f (a : ℕ×ℕ) := weight w a/(modPair a:ℝ)
  have pcount : ((primePairs S z).card:ℝ) ≤ ∑t∈S,detector D w t.1*detector D w t.2 := by
    rw [primePairs,←mul_one (((S.filter _).card):ℝ),←nsmul_eq_mul,←sum_const,sum_filter]
    apply sum_le_sum; intro t _
    split
    · rename_i h
      rw [detector_prime unit w1 bound h.1 h.2.1,detector_prime unit w1 bound h.2.2.1 h.2.2.2,one_mul]
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have wt (a : ℕ×ℕ) (ha : a∈T) : |weight w a|≤1 := by
    obtain ⟨l,r⟩ := mem_product.mp ha
    simpa only [weight,abs_mul,one_mul] using mul_le_mul (wc _ l) (wc _ r) (abs_nonneg _) zero_le_one
  have each (a : ℕ×ℕ) (ha : a∈T) (b : ℕ×ℕ) (hb : b∈T) :
      weight w a*weight w b*(divCount S (modPair a) (modPair b)) ≤ M*(f a*f b)+E := by
    have q := dist a ha b hb
    have s := mul_le_mul (wt a ha) (wt b hb) (abs_nonneg _) zero_le_one
    rw [one_mul] at s
    have prod := mul_le_mul s q (abs_nonneg _) zero_le_one
    rw [one_mul,←abs_mul,←abs_mul] at prod
    have le := (le_abs_self _).trans prod
    dsimp [f]; ring_nf at le ⊢; linarith only [le]
  have main : (∑a∈T,∑b∈T,(M*(f a*f b)+E))=M*(∑a∈T,f a)^2+(D.card:ℝ)^4*E := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    rw [←sum_mul]
    simp only [T,card_product,Nat.cast_mul]
    ring
  rw [expansion] at pcount
  exact pcount.trans ((sum_le_sum (fun a ha => sum_le_sum (each a ha))).trans_eq main)

theorem selberg_pair_bound (S : Finset Lattice) {z : ℕ} (z2 : 2≤z) {M E : ℝ} (mp : 0≤M) (ep : 0≤E)
    (dist : ∀d e : ℕ,0<d → d≤z^2 → 0<e → e≤z^2 →
      |(divCount S d e:ℝ)-M/((d:ℝ)*e)|≤E) :
    ((primePairs S z).card:ℝ)≤M/(log z)^2+(z:ℝ)^4*E := by
  let s := intervalSieve 0 1 (z:ℝ)
  let D := s.prodPrimes.divisors.filter fun d : ℕ => (d:ℝ)≤z
  let w := selbergOptW s (z:ℝ)
  have hz : 1≤(z:ℝ) := by exact_mod_cast (show 1≤z by omega)
  have lg := log_pos (show 1<(z:ℝ) by exact_mod_cast z2)
  have spec (d : ℕ) (hd : d∈D) : 0<d ∧ d≤z := ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,
    by exact_mod_cast (mem_filter.mp hd).2⟩
  have card : D.card≤z := by
    apply le_trans (b:=(Icc 1 z).card) _ (by simp)
    apply card_le_card; intro d hd; exact mem_Icc.mpr (spec d hd)
  have level (a : ℕ×ℕ) (ha : a∈D ×ˢ D) : 0<modPair a ∧ modPair a≤z^2 := by
    obtain ⟨l,r⟩ := mem_product.mp ha
    exact ⟨Nat.lcm_pos (spec _ l).1 (spec _ r).1,
      (Nat.lcm_le_mul (spec _ l).1 (spec _ r).1).trans (by simpa [pow_two] using Nat.mul_le_mul (spec _ l).2 (spec _ r).2)⟩
  have unit : 1∈D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,s.prodPrimes_ne_zero⟩,by simpa using hz⟩
  have t := tensor_bound (S:=S) (D:=D) (w:=w) unit (selbergOptW_one hz) (fun d h => (spec d h).2)
    (fun d _ => selbergOptW_abs_le_one hz d) (fun a ha b hb =>
      dist _ _ (level a ha).1 (level a ha).2 (level b hb).1 (level b hb).2)
  have diag := selbergOptW_double_sum_diag (s:=s) hz
  have idn : (∑a∈D ×ˢ D,weight w a/(modPair a))=(selbergG s z)⁻¹ := by
    rw [sum_product]
    have nu (k : ℕ) : s.nu k=(k:ℝ)⁻¹ := by rfl
    simp_rw [nu] at diag
    simpa only [weight,modPair,div_eq_mul_inv] using diag
  have gg : log (z:ℝ)≤selbergG s z := by
    have a := sum_sqfree_inv_totient_ge_log_succ z
    have base : selbergG s z=∑d∈(selbergPrimeProd (z:ℝ)).divisors.filter (fun d : ℕ => (d:ℝ)≤z),
        (d:ℝ)⁻¹*∏p∈d.primeFactors,(1-(p:ℝ)⁻¹)⁻¹ := by
      unfold selbergG
      apply sum_congr rfl; intro d _; rw [BoundingSieve.selbergTerms_apply]; rfl
    rw [base]
    exact (log_le_log (Nat.cast_pos.mpr (show 0<z by omega)) (by exact_mod_cast Nat.le_succ z)).trans a
  rw [idn] at t
  apply t.trans
  apply add_le_add
  · rw [inv_pow,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left mp (sq_pos_of_pos lg) (pow_le_pow_left₀ lg.le gg 2)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr card) 4) ep

#print axioms selberg_pair_bound
end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail.Panel
