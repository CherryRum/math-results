import Conjectures.Goldbach.LocalLegendreBlockTrace
import AnalyticNumberTheory.PrimeDistribution.Chebyshev
import AnalyticNumberTheory.SieveMethods.BrunTitchmarshFull

/-! Transfer a prime-number theorem on power-length intervals to a quantitative
proportion of prime-rich square rows in every block, for arbitrary starting rows. -/
noncomputable section
open Finset Real Filter Classical Asymptotics
open scoped Topology
namespace LocalLegendre.BlockTrace
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.SieveMethods

def width (α : ℝ) (N : ℕ) := ⌈(N:ℝ)^α/2⌉₊

def weight (N i : ℕ) : ℝ := (rowPrimes (N+i):ℝ)*log N/N

theorem widths {α b : ℝ} (ha : 0<α) (ha' : α<1) (hb : 0<b) :
    ∀ᶠ N : ℕ in atTop, let L := (N:ℝ)^α
      let K := (width α N:ℝ)
      L≤2*K ∧ 2*K≤(1+b)*L ∧ K≤b*N := by
  have natTop := tendsto_natCast_atTop_atTop (R:=ℝ)
  have grows := ((tendsto_rpow_atTop ha).comp natTop).eventually_ge_atTop (2/b)
  have decay := ((tendsto_rpow_neg_atTop (sub_pos.mpr ha')).comp natTop).eventually_lt_const
    (show (0:ℝ)<b/(1+b) by positivity)
  filter_upwards [grows,decay,eventually_ge_atTop (2:ℕ)] with N enough small hn
  intro L K
  have Np : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  change 2/b≤L at enough
  have scale := (div_le_iff₀ hb).mp enough
  have lpos : 0<L := rpow_pos_of_pos Np _
  have ceiling := Nat.le_ceil (L/2)
  have rounding := Nat.ceil_lt_add_one (show 0≤L/2 by positivity)
  change L/2≤K at ceiling
  change K<L/2+1 at rounding
  have upper : 2*K≤(1+b)*L := by linarith only [scale,rounding]
  change (N:ℝ)^(-(1-α))<b/(1+b) at small
  rw [show -(1-α)=α-1 by ring,rpow_sub Np,rpow_one] at small
  have norm : L/(N:ℝ)<b/(1+b) := small
  have prod := (div_lt_div_iff₀ Np (show 0<1+b by linarith)).mp norm
  exact ⟨by linarith only [ceiling],upper,by nlinarith only [prod,upper,mul_nonneg hb.le Np.le]⟩

theorem mass_lower {α b : ℝ} (ha : 0<α) (ha' : α<1) (hb : 0<b) (hb' : b<1/3)
    (pnt : (fun x : ℝ => primePi (x+x^((1+α)/2))-primePi x) ~[atTop]
      fun x => x^((1+α)/2)/log x) :
    ∀ᶠ N : ℕ in atTop, (1-3*b)*width α N≤∑i∈range (width α N),weight N i := by
  let θ := (1+α)/2
  have ratio := (isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (rpow_pos_of_pos (by linarith) θ).ne' (log_pos hx).ne')).mp pnt
  have grow := (tendsto_pow_atTop (by decide : (2:ℕ)≠0) : Tendsto (fun x : ℝ => x^2) atTop atTop).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ratio' := (ratio.comp grow).eventually_const_lt (show 1-b<1 by linarith)
  filter_upwards [ratio',widths ha ha' hb,eventually_ge_atTop (2:ℕ)] with N lower bounds hn
  let K := width α N
  let L := (N:ℝ)^α
  have N1 : 1<(N:ℝ) := by exact_mod_cast (by omega : 1<N)
  have Np := zero_lt_one.trans N1
  have lp := log_pos N1
  have power : ((N:ℝ)^2)^θ=(N:ℝ)*L := by
    rw [←Real.rpow_natCast_mul Np.le]
    change (N:ℝ)^((2:ℝ)*((1+α)/2))=_
    rw [show (2:ℝ)*((1+α)/2)=1+α by ring,rpow_add Np,rpow_one]
  have logeq : log ((N:ℝ)^2)=2*log N := by rw [log_pow]; norm_num
  change 1-b<(primePi ((N:ℝ)^2+((N:ℝ)^2)^θ)-primePi ((N:ℝ)^2))/(((N:ℝ)^2)^θ/log ((N:ℝ)^2)) at lower
  rw [power,logeq] at lower
  have Lp : 0<L := rpow_pos_of_pos Np _
  have low := (lt_div_iff₀ (show 0<(N:ℝ)*L/(2*log N) by positivity)).mp lower
  have endpt : (N:ℝ)^2+N*L≤((N+K:ℕ):ℝ)^2 := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left bounds.1 Np.le,sq_nonneg (K:ℝ)]
  have mono : primePi ((N:ℝ)^2+N*L)≤(((N+K)^2).primeCounting:ℝ) := by
    apply Nat.cast_le.mpr
    apply Nat.monotone_primeCounting
    exact Nat.floor_le_of_le (by exact_mod_cast endpt)
  have start : primePi ((N:ℝ)^2)=((N^2).primeCounting:ℝ) := by
    unfold primePi
    rw [show (N:ℝ)^2=((N^2:ℕ):ℝ) by norm_cast,Nat.floor_natCast]
  rw [start] at low
  have total := telescope N K
  have raw : (1-b)*((N:ℝ)*L/(2*log N))≤∑i∈range K,(rowPrimes (N+i):ℝ) := by linarith only [total,mono,low]
  have rescale := mul_le_mul_of_nonneg_right raw (div_nonneg lp.le Np.le)
  have cancel : ((1-b)*((N:ℝ)*L/(2*log N)))*(log N/N)=(1-b)*L/2 := by
    field_simp [Np.ne',lp.ne']
  rw [cancel] at rescale
  have ksmall : 2*(K:ℝ)≤(1+b)*L := bounds.2.1
  have coeff : 0≤1-3*b := by linarith
  have factor : (1-3*b)*(1+b)≤1-b := by nlinarith [sq_nonneg b]
  have cnt : (1-3*b)*K≤(1-b)*L/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left ksmall coeff,mul_le_mul_of_nonneg_right factor Lp.le]
  simpa [weight,Finset.sum_mul,mul_div_assoc] using cnt.trans rescale

theorem weight_cap {N i : ℕ} {b : ℝ} (hn : 2≤N) (size : ((N+i:ℕ):ℝ)≤(1+b)*N) :
    weight N i≤4+4*b := by
  let m := N+i
  have N1 : 1<(N:ℝ) := by exact_mod_cast (by omega : 1<N)
  have Np := zero_lt_one.trans N1
  have lp := log_pos N1
  have y : 1<(2:ℝ)*m := by exact_mod_cast (show 1<2*m by dsimp [m]; omega)
  have bt := brun_titchmarsh_primeCounting (x:=(m:ℝ)^2) (sq_nonneg _) y
  have row : (rowPrimes m:ℝ)≤2*(2*(m:ℝ))/log (2*m) := by
    have rep : rowPrimes m=(m^2+2*m).primeCounting-(m^2).primeCounting := FactorCensus.strip_card ..
    rw [rep,Nat.cast_sub (Nat.monotone_primeCounting (Nat.le_add_right ..))]
    have lo : (m:ℝ)^2=((m^2:ℕ):ℝ) := by norm_cast
    have hi : (m:ℝ)^2+2*m=((m^2+2*m:ℕ):ℝ) := by norm_cast
    rw [hi,lo,Nat.floor_natCast,Nat.floor_natCast] at bt
    exact bt
  have logs : log N≤log (2*m) := log_le_log Np (by exact_mod_cast (show N≤2*m by dsimp [m]; omega))
  have prod := (le_div_iff₀ (log_pos y)).mp row
  change (rowPrimes m:ℝ)*log N/N≤4+4*b
  apply (div_le_iff₀ Np).mpr
  linarith only [prod,mul_le_mul_of_nonneg_left logs (Nat.cast_nonneg (rowPrimes m)),size]

private theorem entry_cap {α b : ℝ} (ha : 0<α) (ha' : α<1) (hb : 0<b) :
    ∀ᶠ N : ℕ in atTop, ∀ i∈range (width α N), weight N i≤4+4*b := by
  filter_upwards [widths ha ha' hb,eventually_ge_atTop (2:ℕ)] with N bounds hn
  intro i hi
  have iK := (mem_range.mp hi).le
  apply weight_cap hn
  push_cast
  linarith only [bounds.2.2,show (i:ℝ)≤width α N by exact_mod_cast iK]

/-- Density at level t. The hypotheses on the prime number theorem are
isolated so a stronger short-interval theorem can be substituted directly. -/
theorem block_proportion_of_pnt {α t ρ : ℝ} (ha : 0<α) (ha' : α<1) (hr : 0≤ρ)
    (gap : (4-t)*ρ<1-t)
    (pnt : (fun x : ℝ => primePi (x+x^((1+α)/2))-primePi x) ~[atTop]
      fun x => x^((1+α)/2)/log x) (ht : t≤1) :
    ∀ᶠ N : ℕ in atTop, ρ*width α N≤(((range (width α N)).filter (fun i => t≤weight N i)).card:ℝ) := by
  let b := min (1/6) ((1-t-(4-t)*ρ)/(2*(3+4*ρ)))
  have den : 0<3+4*ρ := by linarith
  have bp : 0<b := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have upper : b≤1/6 := min_le_left ..
  have small := (le_div_iff₀ (show 0<2*(3+4*ρ) by positivity)).mp (min_le_right (1/6:ℝ)
    ((1-t-(4-t)*ρ)/(2*(3+4*ρ))))
  change b*(2*(3+4*ρ))≤_ at small
  have frac : (4+4*b-t)*ρ≤1-3*b-t := by nlinarith only [small,gap]
  filter_upwards [mass_lower ha ha' bp (by linarith) pnt,entry_cap ha ha' bp] with N mean cap
  have c := level_count (width α N) (weight N) (1-3*b) (4+4*b) t mean cap
  apply le_of_mul_le_mul_left (a:=4+4*b-t) _ (by linarith)
  calc (4+4*b-t)*(ρ*width α N) = ((4+4*b-t)*ρ)*width α N := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right frac (Nat.cast_nonneg _)).trans c

end LocalLegendre.BlockTrace
