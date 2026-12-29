import Conjectures.Goldbach.LocalLegendreSpectralPartition

noncomputable section
open Finset Filter MeasureTheory
open scoped ComplexConjugate Classical
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta
namespace LocalLegendre.Spectral
set_option maxHeartbeats 800000

open Real

def edge (N i : ℕ) : ℝ := ((N:ℝ)+i)^2

theorem edge_mono (N : ℕ) : Monotone (edge N) := by
  intro i j h
  unfold edge
  gcongr

def exceptional (N b : ℕ) := irregular (edge N) N ((N:ℝ)/(log N)^b)

/-- Uniform discrepancy, simultaneously for all subintervals of each retained row. -/
theorem square_exception_bound (a b : ℕ) :
    ∀ᶠ N : ℕ in atTop, (log N)^a * (exceptional N b).card ≤ (N:ℝ) := by
  have grow := (tendsto_pow_atTop (by decide : 2≠(0:ℕ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually (partition_bound (α:=1/2) (by norm_num) (by norm_num)
    (a+b)),eventually_gt_atTop (1:ℕ)] with N h hn
  have h1 : 1<(N:ℝ) := by exact_mod_cast hn
  have hp := zero_lt_one.trans h1
  have hl := Real.log_pos h1
  have hm : (N:ℝ) ≤ ((N:ℝ)^2)^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow,Real.sqrt_sq hp.le]
  have hb := h N (edge N) ((N:ℝ)/(log N)^b) hm (edge_mono N)
    (by simp [edge]) (by dsimp [edge]; linarith)
  change (log ((N:ℝ)^2))^(a+b) * (exceptional N b).card * ((N:ℝ)/(log N)^b) ≤ (N:ℝ)^2 at hb
  have hc : (log N)^(a+b)*(exceptional N b).card*((N:ℝ)/(log N)^b) ≤ (N:ℝ)^2 := by
    apply le_trans _ hb
    have hh : log N ≤ log ((N:ℝ)^2) := Real.log_le_log hp (by nlinarith)
    gcongr
  rw [pow_add] at hc
  field_simp at hc
  linarith

theorem retained {N i b : ℕ} (hi : i<N) (hg : i ∉ exceptional N b)
    {x y : ℝ} (hx : edge N i ≤ x) (h : x≤y) (hy : y ≤ edge N (i+1)) :
    discrepancy x y ≤ (N:ℝ)/(log N)^b :=
  le_of_not_gt fun hd => hg (mem_filter.mpr ⟨mem_range.mpr hi,x,y,hx,h,hy,hd⟩)

theorem prime_of_increase {x y : ℝ} (hx : 0<x) (h : x ≤ y)
    (ht : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ y := by
  have hπ : primePi x < primePi y := by
    by_contra! hn
    have e := (primePi_mono h).antisymm hn
    have hh := (theta_interval_primePi_comparison hx h).2
    rw [e,sub_self,zero_mul] at hh
    linarith
  rw [primePi_eq_card_primesLE,primePi_eq_card_primesLE] at hπ
  obtain ⟨p,hpy,hpx⟩ := Finset.exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp hπ)
  obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hpy
  refine ⟨p,hp,lt_of_not_ge (fun e => hpx (Nat.mem_primesLE.mpr ⟨Nat.le_floor e,hp⟩)),?_⟩
  exact (Nat.le_floor_iff (hx.le.trans h)).mp hle

/-- All real open subintervals with the given minimum length contain primes. -/
def filled (N i b : ℕ) : Prop :=
  ∀ x y : ℝ, edge N i ≤ x → y ≤ edge N (i+1) → (N:ℝ)/(log N)^b ≤ y-x →
    ∃ p : ℕ, p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) < y

theorem filled_of_retained {N i b : ℕ} (hn : 1 < (N:ℝ)) (hl : 2 < log N)
    (hi : i<N) (hg : i ∉ exceptional N (b+1)) : filled N i b := by
  intro x y hx hy hd
  have hp := zero_lt_one.trans hn
  have hlp : 0 < log N := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by unfold edge; positivity) hx
  have hxy : x < y := by linarith [show 0 < (N:ℝ)/(log N)^b by positivity]
  have hsmall : (N:ℝ)/(log N)^(b+1) < (y-x)/2 := by
    have hh : (N:ℝ)/(log N)^(b+1) < (N:ℝ)/(log N)^b/2 := by
      rw [pow_succ]
      field_simp
      linarith
    linarith
  have hh := retained hi hg hx (show x ≤ (x+y)/2 by linarith)
    (show (x+y)/2 ≤ edge N (i+1) by linarith)
  have ht := (abs_le.mp hh).1
  obtain ⟨p,hp',hpx,hpy⟩ := prime_of_increase hx0 (show x ≤ (x+y)/2 by linarith)
    (by linarith only [ht,hsmall])
  exact ⟨p,hp',hpx,by linarith⟩

theorem holes_bound (a b : ℕ) : ∀ᶠ N : ℕ in atTop,
    (log N)^a * (((range N).filter (fun i => ¬filled N i b)).card:ℝ) ≤ N := by
  filter_upwards [square_exception_bound a (b+1),eventually_gt_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 2]
    with N h hn hl
  have h1 : 1 < (N:ℝ) := by exact_mod_cast hn
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.log_pos h1).le _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  exact by_contra fun hh => hg (filled_of_retained h1 hl (mem_range.mp hi) hh)

end LocalLegendre.Spectral
