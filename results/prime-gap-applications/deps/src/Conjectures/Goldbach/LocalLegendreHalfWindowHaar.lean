import Conjectures.Goldbach.LocalLegendreHuxleyBlocks
import Conjectures.Goldbach.LocalLegendreSlidingVariance

/-! Haar differences along the two chains rooted in the halves of a single
square interval. Scale j compares two adjacent intervals of length 2^j N. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar
open AnalyticNumberTheory.PrimeDistribution

def span (N j : ℕ) := 2^j*N

def mass (N j : ℕ) : ℕ := shortCount (N^2) (span N j)+shortCount (N^2+N) (span N j)

def detail (a h : ℕ) : ℤ := (shortCount (a+h) h:ℤ)-shortCount a h

/-- Positive when the two outer halves together are richer than the inner halves. -/
def contrast (N j : ℕ) : ℤ := detail (N^2) (span N j)+detail (N^2+N) (span N j)

def weightAt (j : ℕ) : ℝ := (1/2)^(j+1)

def loss (N d : ℕ) : ℝ := ∑j∈range d,weightAt j*max 0 (contrast N j:ℝ)

def energy (N d : ℕ) : ℝ := ∑j∈range d,weightAt j*(max 0 (contrast N j:ℝ))^2

theorem join (a h u : ℕ) : shortCount a h+shortCount (a+h) u=shortCount a (h+u) := by
  have eqn (s n : ℕ) : shortCount s n=(s+n).primeCounting-s.primeCounting := FactorCensus.strip_card ..
  rw [eqn,eqn,eqn,Nat.add_assoc]
  have l := Nat.monotone_primeCounting (Nat.le_add_right a h)
  have r := Nat.monotone_primeCounting (show a+h≤a+(h+u) by omega)
  omega

theorem mass_zero (N : ℕ) : mass N 0=rowPrimes N := by
  simp only [mass,span,pow_zero,one_mul,join]
  change shortCount (N^2) (N+N)=shortCount (N^2) (2*N)
  rw [two_mul]

theorem step (N j : ℕ) : (mass N (j+1):ℤ)=2*(mass N j:ℤ)+contrast N j := by
  have h : span N (j+1)=span N j+span N j := by simp only [span,pow_succ]; ring
  simp only [mass,h,←join,Nat.cast_add,contrast,detail]; ring

theorem telescope (N d : ℕ) :
    (mass N d:ℝ)/(2:ℝ)^d = rowPrimes N+∑j∈range d,weightAt j*(contrast N j:ℝ) := by
  induction d with
  | zero => simp [mass_zero]
  | succ d ih =>
    have s : (mass N (d+1):ℝ)=2*(mass N d:ℝ)+(contrast N d:ℝ) := by exact_mod_cast step N d
    rw [s,sum_range_succ,←add_assoc,←ih]
    unfold weightAt; rw [pow_succ,div_pow]; ring

theorem lower_by_loss (N d : ℕ) :
    (mass N d:ℝ)/(2:ℝ)^d-loss N d ≤ rowPrimes N := by
  have le (j : ℕ) (_ : j∈range d) : weightAt j*(contrast N j:ℝ)≤weightAt j*max 0 (contrast N j:ℝ) :=
    mul_le_mul_of_nonneg_left (le_max_right ..) (by unfold weightAt; positivity)
  rw [telescope]; unfold loss
  linarith only [sum_le_sum le]

theorem loss_sq_le_energy (N d : ℕ) : (loss N d)^2≤energy N d := by
  let v (j : ℕ) : ℝ := max 0 (contrast N j:ℝ)
  have pos (j : ℕ) : 0≤weightAt j := by unfold weightAt; positivity
  have cs := sum_mul_sq_le_sq_mul_sq (range d) (fun j => √(weightAt j)) (fun j => √(weightAt j)*v j)
  have prod (j : ℕ) : √(weightAt j)*(√(weightAt j)*v j)=weightAt j*v j := by rw [←mul_assoc,Real.mul_self_sqrt (pos j)]
  simp only [prod,mul_pow,Real.sq_sqrt (pos _)] at cs
  have ws : ∑j∈range d,weightAt j≤1 := by
    have g := sum_geometric_two_le d
    simp only [weightAt,pow_succ,←sum_mul]; linarith only [g]
  have ep : 0≤energy N d := sum_nonneg (fun j _ => mul_nonneg (pos j) (sq_nonneg (v j)))
  exact cs.trans (by simpa only [one_mul,energy,v] using mul_le_mul_of_nonneg_right ws ep)

theorem energy_test {N d : ℕ} {t : ℝ} (tp : 0<t) (supply : t≤(mass N d:ℝ)/(2:ℝ)^d)
    (small : energy N d<t^2) : 0<rowPrimes N := by
  have low := lower_by_loss N d
  have sq := loss_sq_le_energy N d
  have below : loss N d<t := lt_of_not_ge (fun h => (sq.trans_lt small).not_ge (pow_le_pow_left₀ tp.le h 2))
  exact_mod_cast (show (0:ℝ)<rowPrimes N by linarith only [below,low,supply])

def blockDepth (K : ℕ) := Nat.clog 2 (3*K)

def depth (N : ℕ) := blockDepth (width (1/5) N)

/-- A lower bound on the bulk count supplies an outer mean for both chains.
The target row need not have any known prime. -/
theorem supply_of_mass {N K : ℕ} {η : ℝ} (hn : 2≤N) (kp : 0<K) (kn : K≤N)
    (ep : 0≤η) (mean : η*K≤∑i∈range K,weight N i) :
    η*N/(6*log N)≤(mass N (blockDepth K):ℝ)/(2:ℝ)^(blockDepth K) := by
  let d := blockDepth K
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have cover : 3*K≤2^d := Nat.le_pow_clog (by decide) _
  have high : 2^d≤6*K := by
    have pred := Nat.pow_pred_clog_lt_self 2 (show 1<3*K by omega)
    change 2^(d-1)<3*K at pred
    have dn : d≠0 := by intro z; rw [z] at cover; simp at cover; omega
    rw [show d=(d-1)+1 by omega,pow_succ]; omega
  have reach : (N+K)^2≤N^2+span N d := by
    unfold span
    nlinarith only [Nat.mul_le_mul_right N cover,Nat.mul_le_mul_right K kn]
  simp only [weight,mul_div_assoc,←sum_mul,LocalLegendre.BlockTrace.telescope] at mean
  have cnt : (shortCount (N^2) (span N d):ℝ)=(((N^2+span N d).primeCounting:ℝ)-(N^2).primeCounting) := by
    have eqn : shortCount (N^2) (span N d)=(N^2+span N d).primeCounting-(N^2).primeCounting := FactorCensus.strip_card ..
    rw [eqn,Nat.cast_sub (Nat.monotone_primeCounting (Nat.le_add_right ..))]
  have ge : (((N+K)^2).primeCounting:ℝ)-(N^2).primeCounting ≤ (mass N d:ℝ) := by
    simp only [mass,Nat.cast_add,cnt]
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr (Nat.monotone_primeCounting reach),Nat.cast_nonneg (α:=ℝ) (shortCount (N^2+N) (span N d))]
  have bound := mean.trans (mul_le_mul_of_nonneg_right ge (div_nonneg lp.le np.le))
  have hr : (2:ℝ)^d≤6*(K:ℝ) := by exact_mod_cast high
  change η*N/(6*log N)≤(mass N d:ℝ)/(2:ℝ)^d
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [←mul_div_assoc,le_div_iff₀ np] at bound
  nlinarith only [bound,mul_le_mul_of_nonneg_right hr (mul_nonneg ep np.le)]

theorem reservoir :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)/(12*log N) ≤ (mass N (depth N):ℝ)/(2:ℝ)^(depth N) := by
  have mean := mass_lower (α:=1/5) (b:=1/6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (huxley_primePi_shortInterval (by norm_num) (by norm_num))
  filter_upwards [mean,widths (α:=1/5) (b:=1) (by norm_num) (by norm_num) (by norm_num),eventually_ge_atTop (2:ℕ)] with N m size hn
  let K := width (1/5) N
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have kp : 0<K := Nat.ceil_pos.mpr (by positivity)
  have kn : K≤N := by exact_mod_cast (show (K:ℝ)≤N by simpa only [one_mul] using size.2.2)
  have supply := supply_of_mass hn kp kn (by norm_num : (0:ℝ)≤1-3*(1/6:ℝ)) m
  rw [show (1-3*(1/6:ℝ))*N/(6*log N)=N/(12*log N) by ring] at supply
  exact supply

/-- A summable allocation of the allowed outer excess across scales. -/
theorem envelope {N d : ℕ} {t : ℝ} (tp : 0≤t)
    (levels : ∀j∈range d, weightAt j*(contrast N j:ℝ)≤t/((j+1)*(j+2))) :
    loss N d ≤ t-t/((d:ℝ)+1) := by
  have one (j : ℕ) (hj : j∈range d) :
      weightAt j*max 0 (contrast N j:ℝ)≤t/((j+1)*(j+2)) := by
    rcases le_total (contrast N j:ℝ) 0 with h|h
    · rw [max_eq_left h,mul_zero]; positivity
    · rw [max_eq_right h]; exact levels j hj
  apply (sum_le_sum one).trans_eq
  have formula (k : ℕ) : (∑j∈range k,t/(((j:ℝ)+1)*(j+2)))=t-t/((k:ℝ)+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih,Nat.cast_succ]
      field_simp <;> ring
  exact formula d

theorem eventual_of_haar (small : ∀ᶠ N : ℕ in atTop, energy N (depth N)<((N:ℝ)/(12*log N))^2) :
    ∀ᶠ N : ℕ in atTop, 0<rowPrimes N := by
  filter_upwards [reservoir,small,eventually_ge_atTop (2:ℕ)] with N supply budget hn
  exact energy_test (div_pos (by exact_mod_cast (show 0<N by omega))
    (mul_pos (by norm_num) (log_pos (by exact_mod_cast hn)))) supply budget

#print axioms telescope
#print axioms reservoir
#print axioms eventual_of_haar
end LocalLegendre.BlockTrace.HalfHaar
