import Conjectures.Goldbach.LocalLegendreHybridDetector

/-! Use Weyl growth throughout the bounded integration range and combine
it with the two tails of the critical Möbius polynomial. The construction
of the measure and the occupancy estimate follow HuxleyTypeII.lean. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.DirichletLFunctions
namespace LocalLegendre.Hybrid
set_option maxHeartbeats 1200000

open Complex (I)

theorem short_weyl :
    ∃ B : ℝ, 0<B ∧ ∀ {T : ℕ}, 1≤T → ∀ t ∈ Set.Icc (-(6*(T:ℝ))) (6*T),
    ‖riemannZeta ((1/2:ℂ)+t*I)‖ ≤ B*(T:ℝ)^(1/6:ℝ)*(1+Real.log T) := by
  obtain ⟨C,hC,H⟩ := LFunction_weyl_all_heights
  refine ⟨64*C,by positivity,?_⟩
  intro T hT t ht
  have tr : (1:ℝ) ≤ T := by exact_mod_cast hT
  have tp : 0<(T:ℝ) := by linarith
  have a := H (1:DirichletCharacter ℂ 1) t
  rw [DirichletCharacter.LFunction_modOne_eq,Nat.cast_one,Real.one_rpow,mul_one] at a
  have ub : 2+|t|≤8*(T:ℝ) := by
    have r := abs_le.mpr ht
    linarith
  have p : (2+|t|)^(1/6:ℝ) ≤ 8*(T:ℝ)^(1/6:ℝ) := by
    apply (Real.rpow_le_rpow (by positivity) ub (by norm_num : (0:ℝ)≤1/6)).trans
    rw [Real.mul_rpow (by norm_num) tp.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤8)
      (by norm_num : (1/6:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have l : 1+log (2+|t|) ≤ 8*(1+log T) := by
    have g := Real.log_le_log (by positivity) ub
    rw [Real.log_mul (by norm_num) tp.ne'] at g
    linarith [Real.log_nonneg tr,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  apply (a.trans (mul_le_mul (mul_le_mul_of_nonneg_left p hC.le) l
    (by linarith [Real.log_nonneg (by linarith [abs_nonneg t] : 1≤2+|t|)]) (by positivity))).trans_eq
  ring

theorem second_count {K D A : ℝ} (hK : 0<K) (hD : 0<D) (hA : 0<A) :
    ∃ C>0, ∀ {T X : ℕ} {S : Finset ℂ} {W : ℝ}, 1≤T → 1≤X → 0<W →
    (∀ z∈S,0≤z.im ∧ z.im≤2*T) →
    (∀ j<2*T+1,((S.filter (fun z => ⌊z.im⌋₊=j)).card:ℝ)≤K*(1+Real.log T)) →
    (∀ z∈S, 1/(8*A*(1+Real.log T)*W)≤∫ v in -(4*(T:ℝ))..4*T,(1/(1+|v|)^4)*
        (‖riemannZeta ((1/2:ℂ)+((z.im+v:ℝ):ℂ)*I)‖*
         ‖dirichletPoly (fun n => (μ n:ℂ)) X ((1/2:ℂ)+((z.im+v:ℝ):ℂ)*I)‖)) →
    (∀ v>0,(volume.restrict (Set.Ioc (-(6*(T:ℝ))) (6*T))).real
        {t : ℝ | v<‖dirichletPoly (fun n => (μ n:ℂ)) X ((1/2:ℂ)+t*I)‖}≤
        D*X*(1+Real.log T)^3/v^2+D*T*X*(1+Real.log T)^7/v^6) →
    (S.card:ℝ)≤C*(1+Real.log T)^20*
        ((T:ℝ)^(1/3:ℝ)*X*W^2 + (T:ℝ)^2*X*W^6) := by
  obtain ⟨B,hB,weyl⟩ := short_weyl
  let P := 2*π*K
  have hP : 0<P := by dsimp [P]; positivity
  let J := 320*B*A
  let C := P*D*(J^2+J^6)
  have hJ : 0<J := by unfold J; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro T X S W hT hX hW him hcrowd hdet htail
  let L := 1+Real.log T
  have hL : 1≤L := by dsimp [L]; linarith [Real.log_nonneg (show (1:ℝ)≤T by exact_mod_cast hT)]
  have hL0 : 0<L := by linarith
  have hT' : (0:ℝ)<T := by exact_mod_cast hT
  have hX' : (0:ℝ)<X := by exact_mod_cast hX
  by_cases hs : S.Nonempty
  · have hR : 0<(S.card:ℝ) := by exact_mod_cast card_pos.mpr hs
    let f (t : ℝ) := ‖riemannZeta ((1/2:ℂ)+t*I)‖
    let g (t : ℝ) := ‖dirichletPoly (fun n => (μ n:ℂ)) X ((1/2:ℂ)+t*I)‖
    have hf : Continuous f := AnalyticNumberTheory.RiemannZeta.continuous_riemannZeta_half.norm
    have hg : Continuous g := by
      apply Continuous.norm
      apply (AnalyticNumberTheory.RiemannZeta.differentiable_rieszMobiusPolynomial X).continuous.comp
      exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hpeak (t : ℝ) : (∑ z∈S,1/(1+|t-z.im|)^4)≤P*L := by
      have hht : ∀ z∈S,0≤z.im ∧ z.im<(2*T+1:ℕ) := by
        intro z hz; obtain ⟨h₀,h₂⟩ := him z hz; exact ⟨h₀,by push_cast; linarith⟩
      exact (ingham_kernel_sum_le S (show 0≤K*L by positivity) hht hcrowd t).trans_eq (by dsimp only [P]; ring)
    let F := B*(T:ℝ)^(1/6:ℝ)*L
    let V := 1/(8*A*L*W)
    have hV : 0<V := by unfold V; positivity
    have hF : 0<F := by unfold F; positivity
    have hbound := bounded_detector (show 0<P*L by positivity) (show 0<D*X*L^3 by positivity)
      (show 0≤D*T*X*L^7 by positivity) (show 0<π*(S.card:ℝ) by positivity) him hf hg
      (fun t => norm_nonneg _) (fun t => norm_nonneg _) hdet hpeak
      (ingham_kernel_integral_le S (by linarith : -(6*(T:ℝ))≤6*T)) hF (weyl hT) htail
    have res := solve_detector (by positivity : 0<P*L) (by positivity : 0<D*X*L^3)
      (by positivity : 0≤D*T*X*L^7) hR hV hF hbound
    have eq : 40*F/V = J*L^2*(T:ℝ)^(1/6:ℝ)*W := by
      unfold F V J
      field_simp
      ring
    rw [eq] at res
    have c1 : ((T:ℝ)^(1/6:ℝ))^2=(T:ℝ)^(1/3:ℝ) := by
      rw [←Real.rpow_mul_natCast hT'.le]; norm_num
    have c2 : ((T:ℝ)^(1/6:ℝ))^6=(T:ℝ) := by
      rw [←Real.rpow_mul_natCast hT'.le]; norm_num
    let Y := (T:ℝ)^(1/3:ℝ)*X*W^2
    let Z := (T:ℝ)^2*X*W^6
    calc
      _ ≤ P*D*J^2*L^8*Y + P*D*J^6*L^20*Z := by
        apply res.trans_eq
        rw [mul_pow (J*L^2*(T:ℝ)^(1/6:ℝ)) W 2,mul_pow (J*L^2*(T:ℝ)^(1/6:ℝ)) W 6,
          mul_pow (J*L^2) _ 2,mul_pow (J*L^2) _ 6,c1,c2]
        unfold Y Z
        ring
      _ ≤ C*L^20*Y + C*L^20*Z := by
        have y : 0≤Y := by unfold Y; positivity
        have z : 0≤Z := by unfold Z; positivity
        have c : P*D*J^2≤C := by unfold C; gcongr; exact le_add_of_nonneg_right (by positivity)
        have d : P*D*J^6≤C := by unfold C; gcongr; exact le_add_of_nonneg_left (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul c (pow_le_pow_right₀ hL (by decide : 8≤20)) (by positivity) hC.le) y)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d (by positivity)) z)
      _ = _ := (mul_add _ _ _).symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp only [card_empty,Nat.cast_zero]; positivity

#print axioms second_count
end LocalLegendre.Hybrid
