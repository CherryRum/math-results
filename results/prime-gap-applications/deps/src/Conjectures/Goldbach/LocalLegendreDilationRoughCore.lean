import Conjectures.Goldbach.LocalLegendreDilationRoughSquares
import Conjectures.Goldbach.LocalLegendreDilationRoughRoute
import Conjectures.Goldbach.LocalLegendreDilationFactorRoute

/-! Simultaneously remove small prime factors, repeated factors, and
large numbers of distinct factors in the signed square-interval criterion. -/
noncomputable section
open Finset Real Filter
namespace LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail

def roughCut (N : ℕ) := 2^(roughExponent N)

private theorem decay {b : ℕ} (big : 64≤b) : 716800*(b+1)^4≤2^b := by
  induction b,big using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    have s := Nat.pow_le_pow_left (show 6*(b+2)≤7*(b+1) by omega) 4
    rw [mul_pow,mul_pow] at s
    have step : (b+2)^4≤2*(b+1)^4 := by omega
    rw [pow_succ]; change 716800*(b+2)^4≤_
    omega

theorem repeated_window {N k : ℕ} (hn : 2^40960≤N) (nk : N≤k) (kk : k≤N^2) :
    ((repeated N k (roughCut N)).card:ℝ)≤k/(1024*(log N)^2) := by
  let b := roughExponent N
  have np := lt_of_lt_of_le (by positivity : 0<2^40960) hn
  have lg := (Nat.le_log_iff_pow_le (by decide : 1<2) np.ne').mpr hn
  have big : 64≤b := by apply Nat.le_sqrt'.mpr; omega
  have lo := (rough_band N).1
  change 10*b^2≤Nat.log 2 N at lo
  have room : 2*(roughCut N)^3≤N := by
    change 2*(2^b)^3≤N
    rw [←pow_mul,←pow_succ']
    apply le_trans _ (Nat.pow_log_le_self 2 np.ne')
    apply Nat.pow_le_pow_right (by decide)
    apply le_trans _ lo
    nlinarith only [big,Nat.le_self_pow (by decide : 2≠0) b]
  have lower : 716800*((b:ℝ)+1)^4≤(roughCut N:ℝ) := by exact_mod_cast decay big
  have sq := pow_le_pow_left₀ (log_nonneg (show 1≤(N:ℝ) by exact_mod_cast np)) (rough_log_upper np) 2
  change (log (N:ℝ))^2≤(10*((b:ℝ)+1)^2)^2 at sq
  have zp : 0<roughCut N := pow_pos (by decide) _
  have np2 := (one_lt_pow₀ (by decide : 1<(2:ℕ)) (by decide : 40960≠0)).trans_le hn
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast np2)
  have coeff : (7:ℝ)/(roughCut N)≤1/(1024*(log N)^2) := by
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr zp) (by positivity)).mpr
    linarith only [lower,sq]
  apply (repeated_bound zp room nk kk).trans
  calc (7:ℝ)*k/roughCut N = 7/roughCut N*k := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg (α:=ℝ) k)).trans_eq (by ring)

open Classical in
def coreEntry (N k i : ℕ) : ℝ :=
  if avoids (sievingPrimes (roughCut N)) (N^2+i+1) ∧ ¬(N^2+i+1).Prime ∧
    Squarefree (N^2+i+1) ∧ (N^2+i+1).primeFactors.card<factorCut N then sin (theta (i+1) k) else 0

def coreSine (N k : ℕ) : ℝ := ∑i∈range k,coreEntry N k i

def coreTransform (N : ℕ) : ℝ :=
  ∑m∈Ico (2*N) (terminal N),slope m*coreSine N (sampleWidth N m)

theorem core_window {N k : ℕ} (hn : 2^40960≤N) (lg : 4≤log (N:ℝ)) (nk : N≤k) (kk : k≤N^2) :
    |roughComposite (N^2) k (sievingPrimes (roughCut N))-coreSine N k| ≤ 2*k/(1024*(log N)^2) := by
  classical
  let z := roughCut N
  let P := sievingPrimes z
  let a := N^2
  have split (i : ℕ) (hi : i∈range k) :
      |(if avoids P (a+i+1) ∧ ¬(a+i+1).Prime then sin (theta (i+1) k) else 0)-
        (if avoids P (a+i+1) ∧ ¬(a+i+1).Prime ∧ Squarefree (a+i+1) ∧
          (a+i+1).primeFactors.card<factorCut N then sin (theta (i+1) k) else 0)| ≤
      (if i∈repeated N k z then (1:ℝ) else 0)+(if i∈manyFactors N k (factorCut N) then 1 else 0) := by
    have h := abs_sin_le_one (theta (i+1) k)
    simp only [repeated,manyFactors,mem_filter,hi,true_and]
    change |(if _ then _ else _)-(if _ then _ else _)|≤
      (if avoids P (a+i+1) ∧ ¬Squarefree (a+i+1) then (1:ℝ) else 0)+
      (if factorCut N≤(a+i+1).primeFactors.card then 1 else 0)
    split_ifs <;> try simp only [sub_zero,sub_self,abs_zero,zero_add,add_zero]
    all_goals grind
  have sum := sum_le_sum split
  rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at sum
  have subset (S : Finset ℕ) (s : S⊆range k) : (range k).filter (·∈S)=S := by
    ext i; simp only [mem_filter]; exact and_iff_right_of_imp (@s i)
  rw [subset (repeated N k z) (filter_subset _ _),subset (manyFactors N k (factorCut N)) (filter_subset _ _)] at sum
  rw [roughComposite,coreSine,←sum_sub_distrib]
  unfold coreEntry
  apply (abs_sum_le_sum_abs _ _).trans (sum.trans _)
  have n2 : 2≤N := (Nat.le_self_pow (by decide : 40960≠0) 2).trans hn
  linarith only [repeated_window hn nk kk,cut_count n2 lg nk kk,
    show 2*(k:ℝ)/(1024*(log N)^2)=k/(1024*(log N)^2)+k/(1024*(log N)^2) by ring]

theorem core_grid_error : ∀ᶠ N : ℕ in atTop,
    |roughTransform N (fun _ => sievingPrimes (roughCut N))-coreTransform N| ≤ 1/(64*log N) := by
  have nt := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [terminal_square,endpoint_profile,fixed_modulus_fits (by decide : 0<1),
    (tendsto_log_atTop.comp nt).eventually_ge_atTop 4,eventually_ge_atTop (2^40960:ℕ)]
    with N sqr prof room lg hn
  change 4≤log (N:ℝ) at lg
  have np := lt_of_lt_of_le (by positivity : 0<2^40960) hn
  have lp : 0<log (N:ℝ) := by linarith only [lg]
  have bl := Nat.le_ceil (4096*log (N:ℝ))
  change 4096*log (N:ℝ) ≤ bins N at bl
  have b2 : 2≤bins N := by exact_mod_cast (show (2:ℝ)≤bins N by linarith only [bl,lg])
  let g (m : ℕ) := |roughComposite (N^2) (sampleWidth N m) (sievingPrimes (roughCut N))-coreSine N (sampleWidth N m)|
  have cap (m : ℕ) (hm : m∈Ico (2*N) (terminal N)) : g m≤1/(512*(log N)^2)*m := by
    obtain ⟨mn,mh⟩ := mem_Ico.mp hm
    let k := sampleWidth N m
    let Q := gridStep m (bins N) 1
    obtain ⟨_,fit,near,low,_⟩ := grid_spec (a:=N^2) b2 (by decide : 0<1) (room.trans mn)
    change k ≤ m at fit
    change m-k<Q at near
    change bins N*Q ≤ m at low
    have q2 := (Nat.mul_le_mul_right Q b2).trans low
    apply (core_window hn lg (by omega : N≤k) (fit.trans (mh.le.trans sqr))).trans
    calc 2*(k:ℝ)/(1024*(log N)^2)=1/(512*(log N)^2)*k := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr fit) (by positivity)
  have total := weighted_cap g (by omega : 0 < 2*N) prof.1 (by positivity) cap
  have wid := mul_le_mul_of_nonneg_left prof.2.2.1 (show 0≤2*Real.pi*(1/(512*(log (N:ℝ))^2)) by positivity)
  have cutoff : 2*Real.pi*(1/(512*(log (N:ℝ))^2))*log N≤1/(64*log N) := by field_simp; linarith only [pi_lt_four]
  apply le_trans _ (total.trans (wid.trans cutoff))
  rw [roughTransform,coreTransform,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  apply sum_congr rfl; intro m _
  rw [←mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ slope m by unfold slope; positivity)]

theorem core_density : ∀ᶠ N : ℕ in atTop,
    11/(128*log N) ≤ Real.pi/N*rowPrimes N+coreTransform N := by
  filter_upwards [grid_density,fixed_modulus_fits (by decide : 0<1),rough_grid_error,core_grid_error]
    with N den room rough core
  have w := rough (fun _ => sievingPrimes (roughCut N)) (fun _ p h =>
    ⟨(mem_filter.mp h).2,(mem_Icc.mp (mem_filter.mp h).1).2⟩)
  linarith only [den 1 (by decide) room,(abs_le.mp w).2,(abs_le.mp core).2,
    show 7/(64*log (N:ℝ))-1/(128*log N)-1/(64*log N)=11/(128*log N) by ring]

theorem core_implies_many : ∀ᶠ N : ℕ in atTop,
    coreTransform N ≤ 1/(16*log N) → 3*(N:ℝ)/(128*Real.pi*log N) ≤ rowPrimes N := by
  filter_upwards [core_density,eventually_ge_atTop (2:ℕ)] with N den hn cap
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast hn)
  have v : 3/(128*log (N:ℝ))≤Real.pi/N*rowPrimes N := by
    linarith only [den,cap,show 11/(128*log (N:ℝ))-1/(16*log N)=3/(128*log N) by ring]
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp at v; linarith only [v]

theorem sample_cutoff : roughCut (2^40960)=2^64 := by
  rw [roughCut,roughExponent,Nat.log_pow (by decide)]
  change 2^(Nat.sqrt (64^2))=2^64
  rw [Nat.sqrt_eq']

#print axioms sample_cutoff
#print axioms repeated_window
#print axioms core_window
#print axioms core_density
#print axioms core_implies_many
end LocalLegendre.BlockTrace.HalfHaar.Dilation.SquareTail
