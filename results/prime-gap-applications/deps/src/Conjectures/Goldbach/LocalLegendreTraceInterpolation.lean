module

public import Conjectures.Goldbach.LocalLegendreTraceLaplace

@[expose] public section
namespace LocalLegendre.TraceInterpolation
open Finset Polynomial TwoHoles SquarefreeRow TraceLaplace

/-- Remove the contributions at 1/2, 1/4, ..., 1/2^d. -/
noncomputable def kernel (d : ℕ) : ℚ[X] := ∏ j∈range d, (C (2^(j+1):ℚ)*X-1)
def scale (d : ℕ) : ℕ := ∏ j∈range d,(2^(j+1)-1)
def amplitude (m : ℕ) : ℚ := 2/((signal m).natAbs:ℚ)
def total (n d : ℕ) : ℚ := ∑ m∈survivors n, ∏ j∈range d, ((2:ℚ)^(j+1)*amplitude m-1)

theorem evaluate (d : ℕ) (z : ℚ) :
    (kernel d).eval z=∏ j∈range d,((2:ℚ)^(j+1)*z-1) := by simp [kernel,eval_prod]

theorem degree (d : ℕ) : (kernel d).natDegree≤d := by
  induction d with
  | zero => simp [kernel]
  | succ d ih =>
    rw [kernel,prod_range_succ]
    apply (natDegree_mul_le ..).trans
    change (kernel d).natDegree + _ ≤ _
    have b : (C (2^(d+1):ℚ)*X-1).natDegree≤1 := (natDegree_sub_le ..).trans
      (max_le (by simp) (by simp))
    omega

/-- The total uses only the first d+1 ordinary Laplace samples. -/
theorem moments (n d : ℕ) : total n d=∑ j∈range (d+1),(kernel d).coeff j*mass n j := by
  classical
  have expand (m : ℕ) : (kernel d).eval (amplitude m)=
      ∑ j∈range (d+1),(kernel d).coeff j*weight j m := by
    rw [eval_eq_sum_range]
    apply sum_subset (range_mono (Nat.succ_le_succ (degree d)))
    intro j _ h
    simp only [mem_range,not_lt] at h
    simp [coeff_eq_zero_of_natDegree_lt (by omega : (kernel d).natDegree < j)]
  unfold total
  simp_rw [←evaluate,expand]
  rw [sum_comm]
  simp only [mass,mul_sum]

theorem scale_lower (d : ℕ) : 2^(d*(d-1)/2)≤scale d := by
  induction d with
  | zero => simp [scale]
  | succ d ih =>
    have h (i : ℕ) : 2^(i+1)-1≥2^i := by rw [pow_succ]; have := Nat.two_pow_pos i; omega
    have id : (d+1)*d/2=d*(d-1)/2+d := by
      cases d with
      | zero => decide
      | succ k =>
        simp only [Nat.succ_sub_one]
        rw [show (k+1+1)*(k+1)=(k+1)*k+2*(k+1) by ring]; omega
    simp only [Nat.succ_sub_one,scale,prod_range_succ] at *
    rw [id,pow_add]
    exact Nat.mul_le_mul ih (h d)

theorem unit_value (d : ℕ) :
    ∏ j∈range d, ((2:ℚ)^(j+1)*1-1)=scale d := by
  unfold scale
  push_cast [Nat.one_le_two_pow]
  simp

theorem grid_bound {u : ℕ} (positive : 0<u) (d : ℕ) :
    |∏ j∈range d, ((2:ℚ)^(j+1)*(1/2^u)-1)|≤1 := by
  by_cases ub : u≤d
  · have loc : u-1∈range d := mem_range.mpr (by omega)
    rw [prod_eq_zero loc (by rw [show u-1+1=u by omega]; field_simp; ring : (2:ℚ)^(u-1+1)*(1/2^u)-1=0)]
    norm_num
  · rw [abs_prod]
    calc ∏ j∈range d, |(2:ℚ)^(j+1)*(1/2^u)-1| ≤ ∏ _j∈range d,(1:ℚ) := by
           apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
           intro j hj
           have hi := mem_range.mp hj
           have exp : (2:ℚ)^(j+1) ≤ 2^u := pow_le_pow_right₀ (by norm_num) (by omega)
           apply abs_le.mpr
           constructor
           · linarith only [show 0≤(2:ℚ)^(j+1)*(1/2^u) by positivity]
           · rw [mul_one_div]; have := (div_le_one (by positivity)).mpr exp; linarith
         _ = _ := by simp

/-- Every squarefree composite survivor is on the positive dyadic grid. -/
theorem composite_grid {m : ℕ} (large : 1<m) (cop : m.Coprime 6) (sf : Squarefree m) (np : ¬m.Prime) :
    ∃ u : ℕ, 0<u ∧ amplitude m=1/(2:ℚ)^u := by
  let k := m.primeFactors.card
  have tr : signal m=(-2:ℤ)^k := squarefree_signal large cop sf
  have k2 : 2≤k := by
    by_contra! lt
    interval_cases k
    · simp at tr; have e := (classify large cop).1; rw [tr] at e; norm_num at e
    · apply np; apply (prime_iff large cop).mpr; simpa using tr
  let u := k-1
  have ku : k=u+1 := by dsimp [u]; omega
  have amp : amplitude m=1/(2:ℚ)^u := by
    rw [amplitude,tr,Int.natAbs_pow,ku]
    change 2/((2^(u+1):ℕ):ℚ)=_
    push_cast; rw [pow_succ]; field_simp
  exact ⟨u,by omega,amp⟩

private theorem small {m d : ℕ} (large : 1<m) (cop : m.Coprime 6) (sf : Squarefree m) (np : ¬m.Prime) :
    |∏ j∈range d, ((2:ℚ)^(j+1)*amplitude m-1)|≤1 := by
  obtain ⟨u,hu,amp⟩ := composite_grid large cop sf np
  rw [amp]
  exact grid_bound hu d

/-- After dividing by the scale, the uniform error is at most 2n/scale.
Equivalently the nearest integer gives the exact count if scale > 4n. -/
theorem error {n : ℕ} (n2 : 2≤n) (d : ℕ) :
    let P := ((Ioo (n^2) ((n+1)^2)).filter Nat.Prime).card
    |total n d-(scale d:ℚ)*P|≤2*n := by
  classical
  let S := survivors n
  let w (m : ℕ) := ∏ j∈range d,((2:ℚ)^(j+1)*amplitude m-1)
  let F := S.filter Nat.Prime
  have setEq : F=(Ioo (n^2) ((n+1)^2)).filter Nat.Prime := by
    exact TraceLaplace.prime_survivors n2
  have sub : F⊆S := filter_subset ..
  have ones : ∑ m∈F,w m=(scale d:ℚ)*F.card := by
    calc _ = ∑ _m∈F,(scale d:ℚ) := sum_congr rfl (fun m h => by
           obtain ⟨hs,pp⟩ := mem_filter.mp h
           obtain ⟨large,cop,_⟩ := TraceLaplace.domain n2 hs
           have one : amplitude m=1 := by rw [amplitude,(prime_iff large cop).mp pp]; norm_num
           simp only [w,one]; exact unit_value d)
         _ = _ := by simp [mul_comm]
  have count : (S \ F).card≤2*n := by
    have inc : S \ F⊆Ioo (n^2) ((n+1)^2) := fun m h => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp h).1).1).1
    have ct := card_le_card inc
    rw [Nat.card_Ioo,show (n+1)^2=n^2+2*n+1 by ring] at ct; omega
  have eq : total n d-(scale d:ℚ)*F.card=∑ m∈S \ F,w m := by
    have all := sum_sdiff (f:=w) sub
    rw [ones] at all
    change _=total n d at all; linarith only [all]
  dsimp only
  rw [←setEq,eq]
  calc _ ≤ ∑ m∈S \ F, |w m| := abs_sum_le_sum_abs ..
       _ ≤ ∑ _m∈S \ F,(1:ℚ) := sum_le_sum (fun m hm => by
          obtain ⟨hs,no⟩ := mem_sdiff.mp hm
          obtain ⟨large,cop,sf⟩ := TraceLaplace.domain n2 hs
          exact small large cop sf (fun p => no (mem_filter.mpr ⟨hs,p⟩)))
       _ ≤ _ := by simpa using (show ((S \ F).card:ℚ)≤2*n by exact_mod_cast count)

theorem round_count {n d : ℕ} (n2 : 2≤n) (gap : 4*n<scale d) :
    ⌊total n d/(scale d:ℚ)+1/2⌋₊=((Ioo (n^2) ((n+1)^2)).filter Nat.Prime).card := by
  let P := ((Ioo (n^2) ((n+1)^2)).filter Nat.Prime).card
  have e := abs_le.mp (error n2 d)
  change -(2*(n:ℚ))≤total n d-(scale d:ℚ)*P ∧ _ at e
  have g : 4*(n:ℚ)<scale d := by exact_mod_cast gap
  have pos : (0:ℚ)<scale d := by linarith [show (0:ℚ)≤n by positivity]
  have lb : (P:ℚ)-1/2≤total n d/scale d := (le_div_iff₀ pos).mpr (by linarith only [g,e.1,mul_comm (P:ℚ) (scale d:ℚ)])
  have ub : total n d/scale d<(P:ℚ)+1/2 := (div_lt_iff₀ pos).mpr (by linarith only [g,e.2,mul_comm (P:ℚ) (scale d:ℚ)])
  apply (Nat.floor_eq_iff (show 0≤total n d/(scale d:ℚ)+1/2 by linarith only [lb,Nat.cast_nonneg (α:=ℚ) P])).mpr
  exact ⟨by linarith only [lb],by linarith only [ub]⟩

/-- A row-wise inequality sufficient and necessary at the separated scale. -/
theorem prime_in_row_iff {n d : ℕ} (n2 : 2≤n) (gap : 4*n<scale d) :
    (∃ p : ℕ, n^2 < p ∧ p < (n+1)^2 ∧ p.Prime) ↔ 2*(n:ℚ)<total n d := by
  let F := (Ioo (n^2) ((n+1)^2)).filter Nat.Prime
  have e := abs_le.mp (error n2 d)
  change -(2*(n:ℚ))≤total n d-(scale d:ℚ)*F.card ∧ _ at e
  have g : 4*(n:ℚ)<scale d := by exact_mod_cast gap
  constructor
  · rintro ⟨p,lo,hi,pp⟩
    have pos := Finset.card_pos.mpr (show F.Nonempty from ⟨p,mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,hi⟩,pp⟩⟩)
    have count : (1:ℚ)≤F.card := by exact_mod_cast pos
    have ge := mul_le_mul_of_nonneg_left count (Nat.cast_nonneg (scale d) : (0:ℚ)≤_)
    linarith only [ge,g,e.1]
  · intro hit
    have pos : 0<F.card := by
      by_contra! z
      have up := e.2
      change total n d-(scale d:ℚ)*F.card≤2*n at up
      rw [show F.card=0 by omega,Nat.cast_zero,mul_zero,sub_zero] at up
      exact hit.not_ge up
    obtain ⟨p,h⟩ := Finset.card_pos.mp pos
    obtain ⟨band,pp⟩ := mem_filter.mp h
    exact ⟨p,(mem_Ioo.mp band).1,(mem_Ioo.mp band).2,pp⟩

#print axioms prime_in_row_iff
/-- At this scale the simple kernel uses power 68; the interpolating
kernel already separates every row count at degree 12. -/
theorem sample_scale : let n : ℕ := 10^20+160
    scale 11 ≤ 4*n ∧ 4*n < scale 12 ∧ 2^67 ≤ 2*n ∧ 2*n < 2^68 := by decide +kernel

#print axioms sample_scale
#print axioms moments
#print axioms scale_lower
#print axioms round_count
end LocalLegendre.TraceInterpolation
