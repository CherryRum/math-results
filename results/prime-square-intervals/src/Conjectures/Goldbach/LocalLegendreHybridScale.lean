import Conjectures.Goldbach.LocalLegendreHybridDetector

/-! Near Re s = 0.895 the contour length can be taken just below T.
Leave some strict slack in the second-moment exponent for logarithms. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.DirichletLFunctions
namespace LocalLegendre.Hybrid
set_option maxHeartbeats 1200000

def lengthPower : ℝ := 577/1000

def horizon (σ : ℝ) := 999/1000 + 2*max 0 (1-σ-21/200)

def target (σ : ℝ) :=
  if 1-σ ≤ 21/200 then (999/500)*(1-σ) else 4*(1-σ)-1051/5000

theorem target_pos {σ : ℝ} (hs : σ ≤ 1) : 0≤target σ := by
  unfold target
  split <;> linarith

theorem budget {σ : ℝ} (hs : σ ∈ Set.Icc (5/6:ℝ) 1) :
    lengthPower≤horizon σ ∧ horizon σ≤3/2 ∧
    horizon σ*(2*(1-σ)) ≤ target σ ∧
    1+lengthPower*(4-6*σ) ≤ target σ ∧
    1/3+lengthPower+2*(horizon σ*(1/2-σ)) ≤ target σ ∧
    2+lengthPower+6*(horizon σ*(1/2-σ)) ≤ target σ := by
  obtain ⟨l,u⟩ := hs
  unfold lengthPower horizon target
  by_cases h : 1-σ≤21/200
  · rw [ite_eq_left h,max_eq_left (by linarith : 1-σ-21/200≤0)]
    exact ⟨by norm_num,by norm_num,by linarith,by linarith,by linarith,by linarith⟩
  · rw [ite_eq_right h,max_eq_right (by linarith : 0≤1-σ-21/200)]
    have t := mul_nonneg (show 0≤σ-5/6 by linarith) (show 0≤1-σ-21/200 by linarith)
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem cut_range {T σ : ℝ} (ht : 1≤T) (hs : σ ∈ Set.Icc (5/6:ℝ) 1) :
    let X := ⌊T^lengthPower⌋₊
    let Y := T^horizon σ
    1≤X ∧ T^lengthPower/2 ≤ (X:ℝ) ∧ (X:ℝ) ≤ T^lengthPower ∧
      T^lengthPower ≤ T ∧ T^lengthPower ≤ Y ∧ Y ≤ T^(3/2:ℝ) := by
  have p := Real.one_le_rpow ht (by unfold lengthPower; norm_num : 0≤lengthPower)
  have x : 1≤⌊T^lengthPower⌋₊ := (Nat.one_le_floor_iff _).mpr p
  have y : (1:ℝ) ≤ ⌊T^lengthPower⌋₊ := by exact_mod_cast x
  exact ⟨x,by linarith [Nat.lt_floor_add_one (T^lengthPower)],Nat.floor_le (by linarith),
    (Real.rpow_le_rpow_of_exponent_le ht
      (by unfold lengthPower; norm_num : lengthPower≤1)).trans_eq (Real.rpow_one _),
    Real.rpow_le_rpow_of_exponent_le ht (budget hs).1,
    Real.rpow_le_rpow_of_exponent_le ht (budget hs).2.1⟩

theorem balanced {T σ : ℝ} (ht : 1≤T) (hs : σ ∈ Set.Icc (5/6:ℝ) 1) :
    let X := (⌊T^lengthPower⌋₊:ℝ)
    let Y := T^horizon σ
    let Z := T^target σ
    (⌊Y⌋₊:ℝ)^(2*(1-σ)) + T*X^(4-6*σ) ≤ 5*Z ∧
    T^(1/3:ℝ)*X*(Y^(1/2-σ))^2 + T^2*X*(Y^(1/2-σ))^6 ≤ 2*Z := by
  obtain ⟨_,_,a,b,c,d⟩ := budget hs
  obtain ⟨_,low,up,_,_,_⟩ := cut_range ht hs
  have tp : 0<T := by linarith
  let X := (⌊T^lengthPower⌋₊:ℝ)
  let Y := T^horizon σ
  let Z := T^target σ
  have xp : 0<T^lengthPower := by positivity
  have yp : 0<Y := by unfold Y; positivity
  have m : 0≤2*(1-σ) := by linarith [hs.2]
  have i : (⌊Y⌋₊:ℝ)^(2*(1-σ)) ≤ Z := by
    apply (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le yp.le) m).trans
    unfold Y Z
    rw [←Real.rpow_mul tp.le]
    exact Real.rpow_le_rpow_of_exponent_le ht a
  have j : T*X^(4-6*σ) ≤ 4*Z := by
    have w := Real.rpow_le_rpow_of_nonpos (by positivity) low
      (by linarith [hs.1] : 4-6*σ≤0)
    have w2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ))
      (by linarith [hs.2] : -(4-6*σ)≤2)
    rw [Real.rpow_two] at w2
    rw [Real.div_rpow xp.le (by norm_num),div_eq_mul_inv,
      ←Real.rpow_neg (by norm_num : (0:ℝ)≤2)] at w
    have x := w.trans (mul_le_mul_of_nonneg_left w2 (by positivity))
    have y : T*(T^lengthPower)^(4-6*σ) ≤ Z := by
      rw [←Real.rpow_mul tp.le, mul_comm,←Real.rpow_add_one tp.ne',
        add_comm _ (1:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le ht b
    apply (mul_le_mul_of_nonneg_left x tp.le).trans
    linarith only [y]
  have p : T^(1/3:ℝ)*X*(Y^(1/2-σ))^2 ≤ Z := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left up
      (by positivity : 0≤T^(1/3:ℝ))) (sq_nonneg _))
    unfold Y Z
    rw [←Real.rpow_mul tp.le,←Real.rpow_mul_natCast tp.le,
      ←Real.rpow_add tp,←Real.rpow_add tp]
    apply Real.rpow_le_rpow_of_exponent_le ht
    push_cast
    linarith only [c]
  have q : T^2*X*(Y^(1/2-σ))^6 ≤ Z := by
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left up
      (sq_nonneg T)) (show 0≤(Y^(1/2-σ))^6 by positivity))
    unfold Y Z
    rw [←Real.rpow_mul tp.le,←Real.rpow_mul_natCast tp.le,←Real.rpow_two T,
      ←Real.rpow_add tp,←Real.rpow_add tp]
    apply Real.rpow_le_rpow_of_exponent_le ht
    push_cast
    linarith only [d]
  exact ⟨by linarith only [i,j],by linarith only [p,q]⟩

#print axioms balanced
end LocalLegendre.Hybrid
