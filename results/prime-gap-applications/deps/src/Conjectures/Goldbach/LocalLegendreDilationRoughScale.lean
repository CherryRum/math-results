import Conjectures.Goldbach.LocalLegendreDilationBrun

/-! Explicit uniform small-prime filters for a whole first harmonic. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail

private theorem product_cap (z : ℕ) (P : Finset ℕ) (pos : ∀p∈P, 0<p)
    (lim : ∀p∈P,p≤z) : (∏p∈P,(1+2/(p:ℝ))) ≤ ((z:ℝ)+1)^2 := by
  induction z generalizing P with
  | zero =>
    have e : P=∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => (not_lt_of_ge (lim p hp)) (pos p hp))
    simp [e]
  | succ z ih =>
    let Q := P.erase (z+1)
    have b := ih Q (fun p hp => pos p (mem_of_mem_erase hp)) (fun p hp => by
      have := lim p (mem_of_mem_erase hp)
      have := ne_of_mem_erase hp
      omega)
    push_cast
    by_cases h : z+1∈P
    · rw [←insert_erase h,prod_insert (notMem_erase _ _)]
      change (1+2/((z+1:ℕ):ℝ))*(∏p∈Q, (1+2/(p:ℝ))) ≤ _
      push_cast
      apply (mul_le_mul_of_nonneg_left b (by positivity)).trans
      field_simp; nlinarith only [Nat.cast_nonneg (α:=ℝ) z]
    · have eqn : Q=P := erase_eq_of_notMem h
      rw [eqn] at b
      linarith only [b,Nat.cast_nonneg (α:=ℝ) z,sq_nonneg (z:ℝ)]

/-- The filter contains any desired collection of primes up to 2^b.
There is no bound on their product. -/
theorem rough_dyadic {P : Finset ℕ} (b a k : ℕ) (pr : ∀p∈P,p.Prime)
    (lim : ∀p∈P,p≤2^b) :
    |roughSine a k P| ≤ 2*(2:ℝ)^(b*(4*b+1)) + 4*k/(2:ℝ)^(2*b) := by
  have h := finite_rough_bound (Nat.one_le_two_pow) pr lim a k (4*b)
  have prod := product_cap (2^b) P (fun p hp => (pr p hp).pos) lim
  push_cast at h prod
  have z1 : 1≤(2:ℝ)^b := one_le_pow₀ (by norm_num)
  have z2 : ((2:ℝ)^b+1)^2 ≤ 4*((2:ℝ)^b)^2 := by nlinarith only [sq_nonneg ((2:ℝ)^b-1),z1]
  have r : ((∏p∈P,(1+2/(p:ℝ)))/(2:ℝ)^(4*b+1)) ≤ 4/(2:ℝ)^(2*b) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have u := mul_le_mul_of_nonneg_right (prod.trans z2) (show 0≤(2:ℝ)^(2*b) by positivity)
    rw [show 2*b=b*2 by omega,pow_mul] at u ⊢
    rw [show 4*b+1=b*4+1 by omega,pow_succ (2:ℝ) (b*4),pow_mul]
    nlinarith only [u,sq_nonneg (((2:ℝ)^b)^2)]
  have asc := pow_le_pow_right₀ z1 (Nat.le_succ (4*b))
  have v := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) k)
  rw [pow_mul]
  apply h.trans
  rw [two_mul,show 4*(k:ℝ)/2^(2*b)=k*(4/2^(2*b)) by ring]
  exact add_le_add (add_le_add asc (le_refl _)) v

open Classical in
def roughComposite (a k : ℕ) (P : Finset ℕ) : ℝ :=
  ∑i∈range k, if avoids P (a+i+1) ∧ ¬(a+i+1).Prime then sin (theta (i+1) k) else 0

theorem rough_transfer {P : Finset ℕ} {a k : ℕ} (pr : ∀p∈P,p.Prime)
    (lim : ∀p∈P,p≤a) : roughComposite a k P-sine a k=roughSine a k P := by
  classical
  unfold roughComposite sine roughSine
  rw [←sum_sub_distrib]; apply sum_congr rfl; intro i _
  rw [←Nat.add_assoc]
  by_cases h : (a+i+1).Prime
  · have surv : avoids P (a+i+1) := by
      intro p hp dv
      have eqn := (Nat.prime_dvd_prime_iff_eq (pr p hp) h).mp dv
      have := lim p hp
      omega
    simp [surv,h]
  · by_cases surv : avoids P (a+i+1) <;> simp [surv,h]

#print axioms rough_dyadic
#print axioms rough_transfer

def roughExponent (N : ℕ) := Nat.sqrt (Nat.log 2 N / 10)

theorem rough_band (N : ℕ) :
    10*(roughExponent N)^2≤Nat.log 2 N ∧ Nat.log 2 N<10*(roughExponent N+1)^2 := by
  have a := Nat.sqrt_le' (Nat.log 2 N/10)
  have b := Nat.lt_succ_sqrt' (Nat.log 2 N/10)
  change (roughExponent N)^2≤Nat.log 2 N/10 at a
  change Nat.log 2 N/10<(roughExponent N+1)^2 at b
  omega

theorem rough_log_upper {N : ℕ} (np : 0<N) : log (N:ℝ)≤10*((roughExponent N:ℝ)+1)^2 := by
  let b := roughExponent N
  have hi := (rough_band N).2
  have x := log_le_log (Nat.cast_pos.mpr np) (by exact_mod_cast
    (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le : (N:ℝ)≤(2:ℝ)^(Nat.log 2 N+1))
  rw [Real.log_pow] at x
  have y := mul_le_mul_of_nonneg_left (show log (2:ℝ)≤1 by linarith only [log_two_lt_d9])
    (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N+1))
  have hi' : ((Nat.log 2 N+1:ℕ):ℝ)≤10*((b:ℝ)+1)^2 := by exact_mod_cast hi
  linarith only [x,y,hi']

private theorem exp_budget {b : ℕ} (big : 20≤b) : 614400*(b+1)^4≤2^(2*b) := by
  induction b,big using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    have s := Nat.pow_le_pow_left (show 3*(b+2)≤4*(b+1) by omega) 4
    rw [mul_pow,mul_pow] at s
    have step : (b+2)^4≤4*(b+1)^4 := by omega
    rw [show 2*(b+1)=2*b+2 by omega,pow_add]
    change 614400*(b+2)^4≤ _
    omega

theorem rough_window {N k : ℕ} (hn : 2^4000≤N) (nk : N≤k) (a : ℕ)
    {P : Finset ℕ} (pr : ∀p∈P,p.Prime) (lim : ∀p∈P,p≤2^(roughExponent N)) :
    |roughSine a k P| ≤ k/(1024*(log N)^2) := by
  let b := roughExponent N
  have np : 0<N := lt_of_lt_of_le (by positivity : 0<2^4000) hn
  have np' : 1<N := lt_of_lt_of_le (one_lt_pow₀ (by decide : 1<(2:ℕ)) (by decide : 4000≠0)) hn
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast np')
  have lo := (rough_band N).1
  change 10*b^2≤Nat.log 2 N at lo
  have lg := (Nat.le_log_iff_pow_le (by decide : 1<2) np.ne').mpr hn
  have big : 20≤b := by
    apply Nat.le_sqrt'.mpr
    omega
  have up := rough_log_upper np
  change log (N:ℝ)≤10*((b:ℝ)+1)^2 at up
  have keep : 2^(b*(4*b+1)) * 2^(2*b) ≤ k := by
    rw [←pow_add]
    apply le_trans _ ((Nat.pow_log_le_self 2 np.ne').trans nk)
    apply Nat.pow_le_pow_right (by decide)
    apply le_trans _ lo
    nlinarith only [Nat.le_self_pow (by decide : 2≠0) b]
  have keep' : (2:ℝ)^(b*(4*b+1)) * 2^(2*b) ≤ k := by exact_mod_cast keep
  have first : (2:ℝ)^(b*(4*b+1))≤k/2^(2*b) := (le_div_iff₀ (by positivity)).mpr keep'
  have u := rough_dyadic b a k pr lim
  have budget : 614400*((b:ℝ)+1)^4 ≤ (2:ℝ)^(2*b) := by exact_mod_cast exp_budget big
  have sq := pow_le_pow_left₀ lp.le up 2
  have cf : (6:ℝ)/2^(2*b) ≤ 1/(1024*(log N)^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [sq,budget]
  have f := mul_le_mul_of_nonneg_right cf (Nat.cast_nonneg (α:=ℝ) k)
  calc |roughSine a k P| ≤ 2*(2:ℝ)^(b*(4*b+1))+4*k/2^(2*b) := u
       _ ≤ 2*(k/2^(2*b))+4*k/2^(2*b) := by gcongr
       _ = (6/2^(2*b))*(k:ℝ) := by ring
       _ ≤ _ := f.trans_eq (by ring)

#print axioms rough_window

end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail
