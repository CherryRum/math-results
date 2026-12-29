module

public import Conjectures.Goldbach.LocalLegendreTraceInterpolation
public import Conjectures.Goldbach.LocalLegendreAdjacentExample

@[expose] public section
namespace LocalLegendre.RowDecoder
open Finset Polynomial TraceInterpolation TraceLaplace SquarefreeRow

/-- Interpolate alternating signs at 0, 1/8, 1/4, 1/2 and 1. -/
def quartic (y : ℚ) : ℚ :=
  1+y*(-360/7+y*(376+y*(-800+3328/7*y)))

private theorem tail {y : ℚ} (lo : 0≤y) (hi : y≤1/32) : |quartic y|≤1 := by
  let a := -800+3328/7*y
  let b := 376+y*a
  have a0 : a≤0 := by dsimp [a]; linarith
  have a1 : -800≤a := by dsimp [a]; linarith
  have b0 : 0≤b := by dsimp [b]; nlinarith only [mul_le_mul_of_nonneg_left a1 lo,hi]
  have b1 : b≤376 := by dsimp [b]; linarith only [mul_nonpos_of_nonneg_of_nonpos lo a0]
  have c0 : -360/7+y*b≤0 := by nlinarith only [mul_le_mul_of_nonneg_left b1 lo,hi]
  have c1 : -360/7≤-360/7+y*b := by linarith only [mul_nonneg lo b0]
  change |1+y*(-360/7+y*b)|≤1
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left c1 lo,hi]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos lo c0]

noncomputable def filterPoly : ℚ[X] :=
  let Y := C (256:ℚ)*X
  kernel 7 * (1+Y*(C (-360/7:ℚ)+Y*(376+Y*(-800+C (3328/7:ℚ)*Y))))

theorem evaluation (z : ℚ) : filterPoly.eval z=(kernel 7).eval z*quartic (256*z) := by
  simp [filterPoly,quartic]

theorem degree_bound : filterPoly.natDegree≤11 := by
  unfold filterPoly
  apply (natDegree_mul_le ..).trans
  have four : (1+(C (256:ℚ)*X)*(C (-360/7:ℚ)+(C (256:ℚ)*X)*(376+(C (256:ℚ)*X)*(-800+C (3328/7:ℚ)*(C (256:ℚ)*X))))).natDegree≤4 := by
    compute_degree
  exact Nat.add_le_add (degree 7) four

def gain : ℕ := 158490370855225291365

theorem prime_value : filterPoly.eval 1=(gain:ℚ) := by
  rw [evaluation,evaluate,unit_value]
  norm_num [quartic,gain,scale,prod_range_succ]

theorem composite_bound {u : ℕ} (hu : 0<u) : |filterPoly.eval (1/2^u)|≤1 := by
  rw [evaluation,evaluate]
  by_cases h : u≤7
  · have loc : u-1∈range 7 := mem_range.mpr (by omega)
    rw [prod_eq_zero loc (by rw [show u-1+1=u by omega]; field_simp; ring : (2:ℚ)^(u-1+1)*(1/2^u)-1=0)]
    norm_num
  · have q : |quartic (256*(1/2^u))|≤1 := by
      by_cases mid : u≤12
      · have low : 8≤u := by omega
        interval_cases u <;> norm_num [quartic]
      · apply tail (by positivity)
        have b : (2:ℚ)^13≤2^u := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [mul_one_div,div_le_iff₀ (by positivity)]
        norm_num at b; linarith
    rw [abs_mul]
    simpa using mul_le_mul (grid_bound hu 7) q (abs_nonneg _) (by norm_num : (0:ℚ)≤1)

/-- Actual aggregate made from the first twelve ordinary Jacobi Laplace moments. -/
noncomputable def score (n : ℕ) : ℚ :=
  ∑ j∈range 12,filterPoly.coeff j*mass n j

theorem score_eq (n : ℕ) : score n=∑ m∈survivors n,filterPoly.eval (amplitude m) := by
  have term (m : ℕ) : filterPoly.eval (amplitude m)=
      ∑ j∈range 12,filterPoly.coeff j*weight j m := by
    rw [eval_eq_sum_range]
    apply sum_subset (range_mono (Nat.succ_le_succ degree_bound))
    intro j _ hj
    simp only [mem_range,not_lt] at hj
    simp [coeff_eq_zero_of_natDegree_lt (by omega : filterPoly.natDegree<j)]
  simp_rw [term]
  rw [sum_comm]
  simp only [score,mass,mul_sum]

def primeCount (n : ℕ) := ((Ioo (n^2) ((n+1)^2)).filter Nat.Prime).card

theorem error_bound {n : ℕ} (n2 : 2≤n) :
    |score n-(gain:ℚ)*primeCount n|≤2*n/3+2 := by
  classical
  let S := survivors n
  let F := S.filter Nat.Prime
  let w (m : ℕ) := filterPoly.eval (amplitude m)
  have primeSum : ∑ m∈F,w m=(gain:ℚ)*primeCount n := by
    calc _ = ∑ _m∈F,(gain:ℚ) := sum_congr rfl (fun m hm => by
           obtain ⟨hs,pp⟩ := mem_filter.mp hm
           obtain ⟨large,cop,_⟩ := domain n2 hs
           have one : amplitude m=1 := by rw [amplitude,(TwoHoles.prime_iff large cop).mp pp]; norm_num
           simpa only [w,one] using prime_value)
         _ = _ := by simp [F,S,prime_survivors n2,primeCount,mul_comm]
  have all := sum_sdiff (f:=w) (show F⊆S from filter_subset ..)
  rw [primeSum] at all
  have er : score n-(gain:ℚ)*primeCount n=∑ m∈S \ F,w m := by
    rw [score_eq]; linarith only [all]
  rw [er]
  calc _ ≤ ∑ m∈S \ F,|w m| := abs_sum_le_sum_abs ..
       _ ≤ ∑ _m∈S \ F,(1:ℚ) := sum_le_sum (fun m hm => by
          obtain ⟨hs,no⟩ := mem_sdiff.mp hm
          obtain ⟨large,cop,sf⟩ := domain n2 hs
          obtain ⟨u,hu,amp⟩ := composite_grid large cop sf (fun pp => no (mem_filter.mpr ⟨hs,pp⟩))
          simpa only [w,amp] using composite_bound hu)
       _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul,mul_one]
          exact (Nat.cast_le.mpr (card_le_card (sdiff_subset : S \ F⊆S))).trans (survivors_upper n)

/-- A sufficient interval of row indices, independent of the factorization
of the row or any prime witness. -/
theorem decode {n : ℕ} (lo : 2≤n) (hi : 4*n+12<3*gain) :
    ⌊score n/(gain:ℚ)+1/2⌋₊=primeCount n := by
  have e := abs_le.mp (error_bound lo)
  have g : 4*(n:ℚ)+12<3*gain := by exact_mod_cast hi
  have gp : (0:ℚ)<gain := by norm_num [gain]
  have l : (primeCount n:ℚ)-1/2<score n/gain := (lt_div_iff₀ gp).mpr (by
    linarith only [g,e.1,mul_comm (primeCount n:ℚ) (gain:ℚ)])
  have u : score n/gain<(primeCount n:ℚ)+1/2 := (div_lt_iff₀ gp).mpr (by
    linarith only [g,e.2,mul_comm (primeCount n:ℚ) (gain:ℚ)])
  apply (Nat.floor_eq_iff (show 0 ≤ score n/(gain:ℚ)+1/2 by linarith only [l,Nat.cast_nonneg (α:=ℚ) (primeCount n)])).mpr
  exact ⟨by linarith only [l],by linarith only [u]⟩

theorem certified_range {n : ℕ} (lo : 2≤n) (hi : n≤118867778141418968520) :
    ⌊score n/(gain:ℚ)+1/2⌋₊=primeCount n := by
  apply decode lo
  unfold gain; omega

/-- Within the certified range the half-gain threshold strictly separates
empty rows from rows with one or more primes. -/
theorem positive_iff {n : ℕ} (lo : 2≤n) (hi : n≤118867778141418968520) :
    (gain:ℚ)/2<score n ↔ ∃ p : ℕ, n^2<p ∧ p<(n+1)^2 ∧ p.Prime := by
  let F := (Ioo (n^2) ((n+1)^2)).filter Nat.Prime
  have e := abs_le.mp (error_bound lo)
  have nv : (n:ℚ)≤118867778141418968520 := by exact_mod_cast hi
  have g : 2*(n:ℚ)/3+2<(gain:ℚ)/2 := by unfold gain; push_cast; linarith only [nv]
  constructor
  · intro h
    have pos : 0<F.card := by
      by_contra! neg
      have zero : primeCount n=0 := by change F.card=0; omega
      have up := e.2
      rw [zero,Nat.cast_zero,mul_zero,sub_zero] at up
      linarith only [up,g,h]
    obtain ⟨p,hp⟩ := card_pos.mp pos
    obtain ⟨band,pp⟩ := mem_filter.mp hp
    exact ⟨p,(mem_Ioo.mp band).1,(mem_Ioo.mp band).2,pp⟩
  · rintro ⟨p,a,b,pp⟩
    have pos : 0<F.card := card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_Ioo.mpr ⟨a,b⟩,pp⟩⟩
    have c : (1:ℚ)≤primeCount n := by exact_mod_cast pos
    have v := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg gain : (0:ℚ)≤_)
    linarith only [v,e.1,g]

theorem large_example : (gain:ℚ)/2<score AdjacentExample.n := by
  obtain ⟨prime,lower,upper,_⟩ := AdjacentExample.witness
  exact (positive_iff (by decide) (by decide)).mpr ⟨_,lower,upper,prime⟩

#print axioms certified_range
#print axioms large_example
#print axioms decode
#print axioms degree_bound
end LocalLegendre.RowDecoder
