import Conjectures.Goldbach.LocalLegendreRunQuarterHigh

/-! The integral branch still pays for the full range σ ≥ 0.575, without a distribution hypothesis inside a cell. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth.Integral
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

open RunQuarter (Scales smallX limit difficult width_one)
open Complex (I)
open RunCrossing (testIntegral threshold)
open private unit_interval_zero_count from AnalyticNumberTheory.PrimeDistribution.HuxleyDensity
theorem exponent {T N X σ : ℝ} (sc : Scales N T) (h : 1 ≤ T)
    (s : σ ∈ Set.Icc (575/1000:ℝ) 1) (p : 0 ≤ X) (x : X ≤ T^(1/10000:ℝ)) :
    T*X^4 ≤ N^(1995/1000*(1-σ))*((T^(51/100:ℝ))^(σ-1/2))^4 := by
  have t : 0 < T := by linarith
  have n : 0 < N := zero_lt_one.trans_le sc.base
  have u : T^(1994/1000*(1-σ)) ≤ N^(1995/1000*(1-σ)) := by
    apply (Real.rpow_le_rpow t.le sc.hi (by linarith [s.2] : 0 ≤ 1994/1000*(1-σ))).trans
    rw [←Real.rpow_mul n.le]
    exact Real.rpow_le_rpow_of_exponent_le sc.base (by unfold RunQuarter.e;linarith [s.2])
  apply le_trans _ (mul_le_mul_of_nonneg_right u (by positivity))
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p x 4) t.le).trans
  rw [←Real.rpow_mul_natCast t.le,←Real.rpow_mul t.le,←Real.rpow_mul_natCast t.le,
    ←Real.rpow_add t]
  conv_lhs => lhs; rw [←Real.rpow_one T]
  rw [←Real.rpow_add t]
  apply Real.rpow_le_rpow_of_exponent_le h
  push_cast
  linarith [s.1]

theorem scaled {T N X σ A C K L R : ℝ} (sc : Scales N T) (h : 1 ≤ T)
    (s : σ ∈ Set.Icc (575/1000:ℝ) 1) (p : 0 ≤ X) (x : X ≤ T^(1/10000:ℝ))
    (a : 0 < A) (c : 0 < C) (k : 0 < K) (l : 0 < L)
    (u : R*(((T^(51/100:ℝ))^(σ-1/2))/(8*A*L))^4 ≤ C*(K*L)*T*L^4*X^4) :
    R ≤ C*K*(8*A)^4*L^9*N^(1995/1000*(1-σ)) := by
  have t : 0 < T := by linarith
  rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)] at u
  apply le_of_mul_le_mul_right _ (show 0 < ((T^(51/100:ℝ))^(σ-1/2))^4 by positivity)
  linarith only [u,mul_le_mul_of_nonneg_left (exponent sc h s p x)
    (by positivity : 0 ≤ C*K*(8*A)^4*L^9)]

theorem integral_count {A K : ℝ} (a : 0 < A) (k : 0 < K) :
    ∃ B > (0:ℝ),∀ {T X : ℕ} {N σ : ℝ} (S : Finset ℂ), Scales N T → 1 ≤ T →
    σ ∈ Set.Icc (575/1000:ℝ) 1 → (X:ℝ) ≤ (T:ℝ)^(1/10000:ℝ) →
    (∀ z ∈ S,σ ≤ z.re ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
    (∀ v : ℝ,((S.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ K*(1+log T)) →
    (∀ z ∈ S,1/8 ≤ A*(1+log T)*((T:ℝ)^(51/100:ℝ))^(1/2-z.re)*testIntegral T X z) →
    (S.card:ℝ) ≤ B*(1+log T)^9*N^(1995/1000*(1-σ)) := by
  obtain ⟨C,c,h⟩ := RunNarrow.fourth
  refine ⟨C*K*(8*A)^4,by positivity,?_⟩
  intro T X N σ S sc ht s x g cell det
  have t : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have l : 0 < 1+log T := by linarith [log_nonneg t]
  have y := Real.one_le_rpow t (by norm_num : (0:ℝ) ≤ 51/100)
  apply scaled sc t s (Nat.cast_nonneg _) x a c k l
  apply h ht (by positivity) (by positivity)
  · exact fun z j => ⟨(zero_le_one.trans t).trans (g z j).2.1,(g z j).2.2⟩
  · intro j _
    apply le_trans _ (cell (j:ℝ))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z u
    obtain ⟨i,q⟩ := mem_filter.mp u
    have v := (Nat.floor_eq_iff ((zero_le_one.trans t).trans (g z i).2.1)).mp q
    exact mem_filter.mpr ⟨i,v.1,v.2.le⟩
  exact fun z j => threshold a l y (g z j).1 (det z j)

theorem slab_band :
    ∃ D > (0:ℝ), ∀ᶠ T : ℕ in atTop, ∀ {σ N : ℝ}, Scales N T → σ ∈ Set.Icc (575/1000:ℝ) 1 →
    ∀ S : Finset ℂ,
      (∀ z∈S, riemannZeta z=0 ∧ σ≤z.re ∧ z.re<1 ∧ (T:ℝ)≤z.im ∧ z.im≤2*T) →
      (∀ z ∈ S, ¬ difficult T z) →
      (S.card:ℝ) ≤ D*(1+Real.log T)^9*N^((1995/1000:ℝ)*(1-σ)) := by
  obtain ⟨A,hA,hdetect⟩ := huxley_zero_detector
  obtain ⟨K,hK,hunit⟩ := unit_interval_zero_count
  obtain ⟨B,hB,hII⟩ := integral_count hA hK
  refine ⟨B,hB,?_⟩
  have hlog : ∀ᶠ T : ℕ in atTop, 20 ≤ Real.log T :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have pos : (0:ℝ) < 1/10000 := by norm_num
  have gt := (tendsto_rpow_atTop pos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hdetect,hlog,eventually_ge_atTop 16,gt.eventually_ge_atTop 16]
    with T hd hlog hT hxc σ N scales hσ S hS quiet
  change 16 ≤ (T:ℝ)^(1/10000:ℝ) at hxc
  have ht : 1 ≤ T := by omega
  have t : (1:ℝ) ≤ T := by exact_mod_cast ht
  have p : 0 < (T:ℝ) := by linarith
  let X := ⌊(T:ℝ)^(1/10000:ℝ)⌋₊
  let Y := (T:ℝ)^(51/100:ℝ)
  let L := 1+Real.log T
  have l : 1 ≤ L := by dsimp [L]; linarith
  have s := (show (1/10000:ℝ) ≤ 51/100 by norm_num)
  have uy := (show (51/100:ℝ) ≤ 1 by norm_num)
  have hX : 1 ≤ X := (Nat.one_le_floor_iff _).mpr (by linarith)
  have xp : (X:ℝ) ≤ (T:ℝ)^(1/10000:ℝ) := Nat.floor_le (by positivity)
  have hy : (T:ℝ)^(1/10000:ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le t s
  have y : 16 ≤ Y := hxc.trans hy
  have yt : Y ≤ (T:ℝ) := (Real.rpow_le_rpow_of_exponent_le t uy).trans_eq (Real.rpow_one _)
  have y' : Y ≤ (T:ℝ)^(3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le t (by linarith [(show (51/100:ℝ) ≤ 1 by norm_num)])
  have gap : 1/Real.log T ≤ σ-1/2 := (div_le_iff₀ (by linarith)).mpr
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr hσ.1) (sub_nonneg.mpr hlog),hlog,hσ.1])
  have hu := hunit ht (by linarith [hσ.1] : 1/2 ≤ σ) S hS
  apply hII S scales ht hσ xp (fun z i => ⟨(hS z i).2.1,(hS z i).2.2.2⟩) hu
  intro z i
  obtain ⟨a,b,c,f,g⟩ := hS z i
  apply (hd X Y z hX (Nat.cast_le.mp (xp.trans (hy.trans yt))) (xp.trans hy) y y'
    (gap.trans (by linarith)) c f g a).resolve_left
  intro det
  let U := ⌊Y⌋₊
  let I := Ingham.blocks X U
  let D := inghamRieszCoeff X Y
  have un : 1 ≤ U := (Nat.one_le_floor_iff _).mpr (by linarith)
  have j : (I.card:ℝ) ≤ 4*L := by
    apply (Ingham.block_count un).trans
    dsimp [L]
    linarith only [Real.log_nonneg t,Real.log_le_log (by exact_mod_cast (zero_lt_one.trans_le un) : 0 < (U:ℝ))
      ((Nat.floor_le (by linarith : 0 ≤ Y)).trans yt)]
  have sm (k : ℕ) (ik : k ∈ I) :
      ‖dirichletPoly (Ingham.blockCoeff D X U k) (2*2^k) z‖ ≤ 1/(64*L) :=
    le_of_not_ge (fun r => quiet z i ⟨k,ik,r⟩)
  rw [Ingham.tail_by_blocks] at det
  have r := (det.trans (norm_sum_le ..)).trans (sum_le_sum sm)
  rw [sum_const,nsmul_eq_mul] at r
  have v := r.trans (mul_le_mul_of_nonneg_right j (by positivity))
  rw [show 4*L*(1/(64*L)) = (1/16:ℝ) by field_simp;ring] at v
  norm_num at v

open LocalLegendre.Spectral LocalLegendre.SplitLine
open LocalLegendre.Locality (pos_e small_e price pay census_at)


theorem high :
    ∀ᶠ N : ℝ in atTop, ∀ {T : ℕ} {d : ℝ} {S : Finset ℂ}, Scales N T →
      0 ≤ d → d ≤ 1-(575/1000:ℝ) → S ⊆ Spectral.box N Locality.e → (∀ z ∈ S, 1-z.re ≤ d) →
      (∀ z ∈ S, (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
      (∀ z ∈ S, ¬ difficult T z) →
      mass S ≤ N^(2*Locality.e+(1995/1000:ℝ)*d) := by
  obtain ⟨D,hD,band⟩ := slab_band
  obtain ⟨M,mh⟩ := eventually_atTop.1 band
  filter_upwards [price,pay 9 hD,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<741/1000)).eventually_ge_atTop (M:ℝ)]
    with N price' pay' lim T d S sc hd hu sub near heights quiet
  have t := (width_one sc.base).trans sc.lo
  have np := zero_lt_one.trans_le sc.base
  have h := mh T (Nat.cast_le.mp (show (M:ℝ) ≤ T from lim.trans sc.lo))
    sc (show 1-d ∈ Set.Icc (575/1000:ℝ) 1 by constructor <;> linarith) S
    (fun z hz => by
      obtain ⟨a,_,b,_⟩ := mem_nontrivialZerosUpTo.mp (sub hz)
      exact ⟨a,by linarith [near z hz],b,heights z hz⟩) quiet
  rw [sub_sub_cancel] at h
  have cnt := h.trans (mul_le_mul_of_nonneg_right (pay' t sc.hi) (by positivity))
  have each (z : ℂ) (hz : z ∈ S) : (zeroMultiplicity z:ℝ) ≤ N^Locality.e := by
    obtain ⟨a,b,c,f⟩ := mem_nontrivialZerosUpTo.mp (sub hz)
    have one : ({z}:Finset ℂ) ⊆ nontrivialZerosUpTo |z.im| := by
      exact singleton_subset_iff.mpr (mem_nontrivialZerosUpTo.mpr ⟨a,b,c,le_rfl⟩)
    have r := price' (abs_nonneg z.im) le_rfl f one (by simp)
    simpa [mass] using r
  apply (sum_le_sum each).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right cnt (by positivity : 0 ≤ N^Locality.e)).trans_eq
  rw [←Real.rpow_add np,←Real.rpow_add np]
  congr 1
  ring

#print axioms exponent
#print axioms scaled
#print axioms integral_count
#print axioms slab_band
#print axioms high
end LocalLegendre.RunFifth.Integral
