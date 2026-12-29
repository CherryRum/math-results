import Conjectures.Goldbach.LocalLegendreFactorTracks
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
open Finset Real Filter
namespace LocalLegendre.RotatedFactors
open FactorTracks

private def weighted (N : ℕ) := ∑p∈N.primesLE, log p/sqrt p

private theorem weighted_bound (N : ℕ) : weighted N≤4*log 4*sqrt N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases Nat.eq_zero_or_pos N with rfl|np
    · simp [weighted,Nat.primesLE]
    let M := N/4
    have ml : M<N := Nat.div_lt_self np (by decide)
    have sub := Nat.primesLE_mono ml.le
    have nr : (0:ℝ)<N := by exact_mod_cast np
    have root := Real.sqrt_pos.mpr nr
    have l4 := log_nonneg (by norm_num : (1:ℝ)≤4)
    have quarter : 2*sqrt M≤sqrt N := by
      apply (sq_le_sq₀ (by positivity) root.le).mp
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt nr.le]
      norm_num; exact_mod_cast (show 4*M≤N by dsimp [M]; omega)
    let H := N.primesLE\M.primesLE
    have term (p : ℕ) (hp : p∈H) : log p/sqrt p*sqrt N≤2*log p := by
      obtain ⟨mem,out⟩ := mem_sdiff.mp hp
      have prime := (Nat.mem_primesLE.mp mem).2
      have mp : M<p := lt_of_not_ge fun le => out (Nat.mem_primesLE.mpr ⟨le,prime⟩)
      have pr : (0:ℝ)<p := by exact_mod_cast prime.pos
      have pl := log_nonneg (by exact_mod_cast prime.one_lt.le : (1:ℝ)≤p)
      have span : sqrt N≤2*sqrt p := by
        apply (sq_le_sq₀ root.le (by positivity)).mp
        rw [mul_pow,Real.sq_sqrt pr.le,Real.sq_sqrt nr.le]
        norm_num; exact_mod_cast (show N≤4*p by dsimp [M] at mp; omega)
      have bound := mul_le_mul_of_nonneg_left span (div_nonneg pl (sqrt_nonneg (p:ℝ)))
      convert bound using 1
      field_simp [(Real.sqrt_pos.mpr pr).ne']
    have cap := sum_le_sum term
    rw [←sum_mul,←mul_sum] at cap
    have th := Chebyshev.theta_le_log4_mul_x nr.le
    rw [Chebyshev.theta_eq_sum_primesLE_log] at th
    have rem : (∑p∈H,log p)≤log 4*N := (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ =>
      log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))).trans th
    have rest : (∑p∈H,log p/sqrt p)≤2*log 4*sqrt N := by
      apply le_of_mul_le_mul_right _ root
      rw [show 2*log 4*sqrt N*sqrt N=2*log 4*(sqrt N)^2 by ring,Real.sq_sqrt nr.le]
      linarith only [cap,rem]
    have split := sum_sdiff (f:=fun p : ℕ => log p/sqrt p) sub
    change (∑p∈H,log p/sqrt p)+weighted M=weighted N at split
    linarith only [split,rest,ih M ml,mul_le_mul_of_nonneg_left quarter (by positivity : 0≤2*log 4)]

/-- The unit covers semiprimes. All primes up to the cube root of the
upper endpoint can occur as the first factor of a triple. -/
def cofactors (n : ℕ) := insert 1 ⌊limit n⌋₊.primesLE

theorem cofactor_pos {n k : ℕ} (mem : k∈cofactors n) : 1≤k := by
  rcases mem_insert.mp mem with eqn|pm
  · omega
  · exact (Nat.mem_primesLE.mp pm).2.pos

theorem cofactor_weights : ∃ C : ℝ, 1≤C ∧ ∀ᶠ n : ℕ in atTop,
    let x := (n:ℝ)+1
    let K := cofactors n
    (∑k∈K,1/sqrt k)*log x≤C*x^(1/3:ℝ) ∧
    (K.card:ℝ)*log x≤C*limit n ∧
    (∑k∈K,1/(k:ℝ))≤1+log x := by
  let C := 2+(81/20:ℝ)*(4*log 4)
  have c1 : 1≤C := by dsimp only [C]; linarith only [Real.log_nonneg (by norm_num : (1:ℝ)≤4)]
  have top : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).bound (by norm_num : (0:ℝ)<1)
  have small₂ := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<7/81)).bound (by norm_num : (0:ℝ)<1)
  refine ⟨C,c1,?_⟩
  filter_upwards [top.eventually small,top.eventually small₂,eventually_ge_atTop (1:ℕ)] with n sm sm₂ hn
  intro x K
  have xp : 1<x := by dsimp only [x]; linarith only [show (1:ℝ)≤n by exact_mod_cast hn]
  have x0 := zero_lt_one.trans xp
  have lp := log_pos xp
  let B := ⌊limit n⌋₊
  let P := B.primesLE.filter (fun p : ℕ => x^(20/81:ℝ)≤p)
  have LB : 1≤limit n := Real.one_le_rpow xp.le (by norm_num)
  have B1 : 1≤B := Nat.le_floor (by simpa using LB)
  have Bound := Nat.floor_le (zero_le_one.trans LB)
  have eu : sqrt (limit n)=x^(1/3:ℝ) := by
    change sqrt (x^(2/3:ℝ))=x^(1/3:ℝ)
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul x0.le]; norm_num
  have pbound (p : ℕ) (hp : p∈P) : 1/sqrt p*log x≤(81/20:ℝ)*(log p/sqrt p) := by
    obtain ⟨pp,large⟩ := mem_filter.mp hp
    have dd := log_le_log (Real.rpow_pos_of_pos x0 _) large
    rw [Real.log_rpow x0] at dd
    have pr : (0:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp pp).2.pos
    field_simp [(Real.sqrt_pos.mpr pr).ne']
    linarith only [dd]
  have total := sum_le_sum pbound
  rw [←sum_mul,←mul_sum] at total
  have prime_budget : (∑p∈P,log p/sqrt p)≤4*log 4*x^(1/3:ℝ) := by
    calc _ ≤ weighted B := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
                       (fun p hp _ => div_nonneg (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)) (sqrt_nonneg _))
         _ ≤ 4*log 4*sqrt B := weighted_bound B
         _ ≤ _ := by rw [←eu]; gcongr
  have out : 1∉B.primesLE := fun hm => Nat.not_prime_one (Nat.mem_primesLE.mp hm).2
  change ‖log x‖≤1*‖x^(1/3:ℝ)‖ at sm
  rw [Real.norm_of_nonneg lp.le,Real.norm_of_nonneg (Real.rpow_nonneg x0.le _),one_mul] at sm
  let T := B.primesLE\P
  have subT : T⊆Icc 1 ⌊x^(20/81:ℝ)⌋₊ := by
    intro p hp
    obtain ⟨mem,short⟩ := mem_sdiff.mp hp
    have ls : (p:ℝ)<x^(20/81:ℝ) := lt_of_not_ge fun ge => short (mem_filter.mpr ⟨mem,ge⟩)
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp mem).2.pos,Nat.le_floor ls.le⟩
  have sizeT : (T.card:ℝ)≤x^(20/81:ℝ) := (Nat.cast_le.mpr ((card_le_card subT).trans_eq (by simp))).trans (Nat.floor_le (by positivity))
  have part := sum_le_sum (s:=T) (fun p hp => show 1/sqrt p≤1 from
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (by
      simpa using Real.sqrt_le_sqrt (by exact_mod_cast (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2.one_lt.le : (1:ℝ)≤p))).trans_eq (by norm_num))
  simp only [sum_const,nsmul_eq_mul,mul_one] at part
  change ‖log x‖≤1*‖x^(7/81:ℝ)‖ at sm₂
  rw [Real.norm_of_nonneg lp.le,Real.norm_of_nonneg (Real.rpow_nonneg x0.le _),one_mul] at sm₂
  have small_cost : (∑k∈T,1/sqrt k)*log x≤x^(1/3:ℝ) := by
    apply (mul_le_mul (part.trans sizeT) sm₂ lp.le (Real.rpow_nonneg x0.le _)).trans_eq
    rw [←Real.rpow_add x0]; norm_num
  have split := sum_sdiff (f:=fun p : ℕ => 1/sqrt p) (show P⊆B.primesLE from filter_subset ..)
  have first : (∑k∈K,1/sqrt k)*log x≤C*x^(1/3:ℝ) := by
    change (∑k∈insert 1 B.primesLE,1/sqrt k)*log x≤_
    rw [sum_insert out,←split]
    norm_num only [Nat.cast_one,Real.sqrt_one,div_one]
    change (1+((∑p∈T,1/sqrt p)+(∑p∈P,1/sqrt p)))*log x≤_
    dsimp only [C]
    linarith only [total,prime_budget,sm,small_cost]
  have kle (k : ℕ) (hk : k∈K) : k≤B := by
    rcases mem_insert.mp hk with hh|mem
    · omega
    · exact (Nat.mem_primesLE.mp mem).1
  have each (k : ℕ) (hk : k∈K) : (1:ℝ)≤1/sqrt k*sqrt (limit n) := by
    have pr : (0:ℝ)<k := by exact_mod_cast cofactor_pos hk
    have rr := Real.sqrt_le_sqrt ((Nat.cast_le.mpr (kle k hk)).trans Bound)
    field_simp [(Real.sqrt_pos.mpr pr).ne']; exact rr
  have count := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,mul_one,←sum_mul] at count
  have sub : K⊆Icc 1 B := fun k hk => mem_Icc.mpr ⟨cofactor_pos hk,kle k hk⟩
  have recip := sum_le_sum_of_subset_of_nonneg (f:=fun k : ℕ => 1/(k:ℝ)) sub (fun _ _ _ => by positivity)
  have harmon := harmonic_le_one_add_log B
  rw [harmonic_eq_sum_Icc] at harmon
  push_cast at harmon
  have cap := log_le_log (show (0:ℝ)<B by exact_mod_cast B1) (Bound.trans (by
    change x^(2/3:ℝ)≤x
    simpa using Real.rpow_le_rpow_of_exponent_le xp.le (by norm_num : (2/3:ℝ)≤1)))
  refine ⟨first,?_,?_⟩
  · rw [←eu] at first
    have h := mul_le_mul_of_nonneg_right first (Real.sqrt_nonneg (limit n))
    have q := mul_le_mul_of_nonneg_right count lp.le
    nlinarith only [q,h,congrArg (fun v : ℝ => C*v) (Real.sq_sqrt (zero_le_one.trans LB))]
  · simpa only [one_div] using recip.trans (by simpa only [one_div] using harmon.trans (add_le_add_right cap 1))

end LocalLegendre.RotatedFactors
