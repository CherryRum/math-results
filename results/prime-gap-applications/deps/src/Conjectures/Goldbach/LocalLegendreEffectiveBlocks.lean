import Conjectures.Goldbach.LocalLegendreBlockDensity
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Effective dyadic blocks complement the non-effective, shorter Huxley blocks. -/
noncomputable section
open Finset Real
namespace LocalLegendre.BlockTrace
open AnalyticNumberTheory.SieveMethods

theorem dyadic_mass {N : ℕ} (hn : 2^16≤N) :
    (N:ℝ)/4≤∑i∈range N,weight N i := by
  have lowerN : (2:ℝ)^16≤N := by exact_mod_cast hn
  have N1 : 1<(N:ℝ) := by linarith
  have np := zero_lt_one.trans N1
  have lp := log_pos N1
  have L := Real.log_le_log (show 0<(2:ℝ)^16 by norm_num) lowerN
  rw [log_pow] at L
  norm_num only [Nat.cast_ofNat] at L
  have top := Chebyshev.pi_ge_of_four_le (n:=(N+N)^2)
    (by
      have h : 2≤N+N := by omega
      exact Nat.pow_le_pow_left h 2)
  have logs : log (((N+N)^2:ℕ):ℝ)=2*(log N+log 2) := by
    push_cast
    rw [show (N:ℝ)+N=N*2 by ring,log_pow,log_mul np.ne' (by norm_num)]; norm_num
  rw [logs] at top
  have base := brun_titchmarsh_primeCounting (x:=0) (y:=(N:ℝ)^2) le_rfl
    (one_lt_pow₀ N1 (by decide : (2:ℕ)≠0))
  rw [zero_add,show (N:ℝ)^2=((N^2:ℕ):ℝ) by norm_cast,Nat.floor_natCast] at base
  simp only [Nat.floor_zero,Nat.primeCounting_zero,Nat.cast_zero,sub_zero] at base
  have logStart : log ((N^2:ℕ):ℝ)=2*log N := by push_cast; rw [log_pow]; norm_num
  rw [logStart] at base
  have head := (le_div_iff₀ (by positivity)).mp base
  let τ := (((N+N)^2).primeCounting:ℝ)
  have tp : 0≤τ := Nat.cast_nonneg _
  have l2 : 2/3≤log 2 := by linarith only [log_two_gt_d9]
  have positive : 0<2*(log N+log 2) := by linarith
  have tail := (div_le_iff₀ positive).mp top
  change (((N+N)^2:ℕ):ℝ)*log 2≤τ*(2*(log N+log 2)) at tail
  push_cast at tail head
  have sq : (((N:ℝ)+N)^2)=(4*N^2:ℝ) := by ring
  rw [sq] at tail
  have budget : (5/4)*(N:ℝ)^2≤τ*log N := by
    nlinarith only [tail,mul_le_mul_of_nonneg_left L tp,
      mul_le_mul_of_nonneg_left l2 (sq_nonneg (N:ℝ)),sq_nonneg (N:ℝ)]
  have diff : (N:ℝ)^2/4≤(τ-(N^2).primeCounting)*log N := by nlinarith only [head,budget]
  have sum := telescope N N
  change (∑i∈range N,(rowPrimes (N+i):ℝ))=τ-(N^2).primeCounting at sum
  rw [←sum] at diff
  simp only [weight,mul_div_assoc,←sum_mul]
  rw [←mul_div_assoc,le_div_iff₀ np]
  linarith only [diff]

/-- Effective for every starting row from 65536, with explicit count and level. -/
theorem effective_dyadic {N : ℕ} (hn : 2^16≤N) :
    (N:ℝ)/63≤(((range N).filter (fun i => (N:ℝ)/(8*log N)≤rowPrimes (N+i))).card:ℝ) := by
  have cap (i : ℕ) (hi : i∈range N) : weight N i≤8 := by
    have h := weight_cap (N:=N) (i:=i) (b:=1) (by omega) (by
      push_cast; linarith only [show (i:ℝ)≤N by exact_mod_cast (mem_range.mp hi).le])
    norm_num at h; exact h
  have mean := dyadic_mass hn
  have count := level_count N (weight N) (1/4) 8 (1/8) (by linarith only [mean]) cap
  have same (i : ℕ) : (1/8≤weight N i) ↔ (N:ℝ)/(8*log N)≤rowPrimes (N+i) := by
    have n1 : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
    have lp := log_pos n1
    rw [weight,le_div_iff₀ (zero_lt_one.trans n1),div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith only [h]
  simp_rw [same] at count
  linarith only [count]

/-- At an explicitly named prime scale near 10^60, a certified lower bound
for the number of distinct rows containing at least 2·10^27 primes each. -/
theorem large_block :
    let N : ℕ := 2^100
    2*10^28≤((range N).filter (fun i => 2*10^27≤rowPrimes (N+i))).card := by
  intro N
  have mass := effective_dyadic (N:=N) (by decide)
  have logeq : log (N:ℝ)=100*log 2 := by
    change log (((2^100:ℕ):ℝ))=_
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]; norm_num
  have lp := log_pos (show 1<(N:ℝ) by exact_mod_cast (show 1<N by decide))
  have lo : (2*10^27:ℝ)≤N/(8*log N) := by
    rw [le_div_iff₀ (by positivity),logeq]
    change _≤((2^100:ℕ):ℝ)
    push_cast
    linarith only [log_two_lt_d9]
  have sub : (range N).filter (fun i => (N:ℝ)/(8*log N)≤rowPrimes (N+i))⊆
      (range N).filter (fun i => 2*10^27≤rowPrimes (N+i)) := by
    intro i hi
    obtain ⟨mem,val⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem,by exact_mod_cast lo.trans val⟩
  have num : (2*10^28:ℝ)≤N/63 := by norm_num [N]
  exact_mod_cast num.trans (mass.trans (Nat.cast_le.mpr (card_le_card sub)))

#print axioms effective_dyadic
#print axioms large_block
end LocalLegendre.BlockTrace
