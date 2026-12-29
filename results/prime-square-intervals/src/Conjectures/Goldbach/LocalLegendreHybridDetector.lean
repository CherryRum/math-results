import AnalyticNumberTheory.PrimeDistribution.HuxleyDensity
import AnalyticNumberTheory.PrimeDistribution.PointwiseZetaDensity

/-! Adapt the weighted measure proof in HuxleyTypeII.lean. Use the mass
of the measure and a pointwise bound on f instead of a global fourth moment. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.DirichletLFunctions
namespace LocalLegendre.Hybrid
set_option maxHeartbeats 1200000

theorem bounded_detector {T : ℕ} {S : Finset ℂ} {A B C r V F : ℝ}
    (hA : 0<A) (hB : 0<B) (hC : 0≤C) (hr : 0<r)
    (him : ∀ z ∈ S, 0 ≤ z.im ∧ z.im ≤ 2*T) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ t, 0≤f t) (hg0 : ∀ t, 0≤g t)
    (hdet : ∀ z ∈ S, V ≤ ∫ v in -(4*(T:ℝ))..4*T, (1/(1+|v|)^4)*(f (z.im+v)*g (z.im+v)))
    (hpeak : ∀ t, (∑ z∈S,1/(1+|t-z.im|)^4)≤A)
    (hmass : (∫ t in -(6*(T:ℝ))..6*T, ∑ z∈S,1/(1+|t-z.im|)^4)≤r)
    (hF : 0<F) (hbound : ∀ t ∈ Set.Icc (-(6*(T:ℝ))) (6*T),f t ≤ F)
    (htail : ∀ v>0,(volume.restrict (Set.Ioc (-(6*(T:ℝ))) (6*T))).real {t | v<g t}≤B/v^2+C/v^6) :
    (S.card:ℝ)*V≤(r*F^4)^(1/4:ℝ)*((5:ℝ)^(3/4:ℝ)*
      ((A*B)^(1/2:ℝ)*r^(1/4:ℝ)+(A*C)^(1/6:ℝ)*r^(7/12:ℝ))) := by
  let b := 6*(T:ℝ)
  have hb : -b≤b := by dsimp [b]; linarith [Nat.cast_nonneg (α:=ℝ) T]
  let ν := (volume:Measure ℝ).restrict (Set.Ioc (-b) b)
  let _ : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (volume.restrict (Set.Ioc (-b) b)))
  let w (t : ℝ) := ∑ z∈S,1/(1+|t-z.im|)^4
  have hw : Continuous w := by
    apply continuous_finsetSum; intro z _
    exact continuous_const.div ((continuous_const.add (continuous_id.sub continuous_const).abs).pow 4)
      (fun t => by change (1+|t-z.im|)^4≠0; positivity)
  have hw0 (t : ℝ) : 0≤w t := sum_nonneg (fun _ _ => by positivity)
  let W := fun t => ENNReal.ofReal (w t)
  let νw := ν.withDensity W
  have hwm : Measurable W := hw.measurable.ennreal_ofReal
  have hwt : ∀ᵐ t ∂ν, W t<⊤ := .of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hdom : νw≤ENNReal.ofReal A • ν := by
    rw [←withDensity_const]
    exact withDensity_mono (.of_forall (fun t => ENNReal.ofReal_le_ofReal (hpeak t)))
  have hfinite (E : Set ℝ) : (ENNReal.ofReal A • ν) E≠⊤ := by
    rw [smul_apply,smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  let _ : IsFiniteMeasure νw := ⟨(hdom Set.univ).trans_lt ((hfinite _).lt_top)⟩
  have hreal (E : Set ℝ) : νw.real E≤A*ν.real E := by
    have he := ENNReal.toReal_mono (hfinite E) (hdom E)
    simpa only [measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hA.le] using he
  have heq (G : ℝ → ℝ) : (∫ t,G t ∂νw)=∫ t in -b..b,w t*G t := by
    rw [intervalIntegral.integral_of_le hb]
    simpa only [νw,W,smul_eq_mul,ENNReal.toReal_ofReal (hw0 _)] using
      (integral_withDensity_eq_integral_toReal_smul hwm hwt G)
  have hm : νw.real Set.univ≤r := by
    have he := heq (fun _ => (1:ℝ))
    simp only [integral_const,smul_eq_mul,mul_one] at he
    exact he.le.trans hmass
  have hfi : Integrable (fun t => f t^4) νw := by
    apply (integrable_withDensity_iff_integrable_smul' hwm hwt).mpr
    simp only [W,ENNReal.toReal_ofReal (hw0 _),smul_eq_mul]
    change IntegrableOn (fun t => w t*(f t)^4) (Set.Ioc (-b) b) volume
    have hc : Continuous (fun t => w t*(f t)^4) := hw.mul (hf.pow 4)
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have htail' (v : ℝ) (hv : 0<v) : νw.real {t | v<g t}≤(A*B)/v^2+(A*C)/v^6 :=
    (hreal _).trans ((mul_le_mul_of_nonneg_left (htail v hv) hA.le).trans_eq (by ring))
  have hh := mixed_weak_holder hf.measurable.aemeasurable hg.measurable.aemeasurable hf0 hg0 hfi
    (mul_pos hA hB) (mul_nonneg hA.le hC) hr hm htail'
  have hf4 : (∫ t,f t^4 ∂νw)≤r*F^4 := by
    rw [heq]
    calc
      _ ≤ ∫ t in -b..b,w t*F^4 := intervalIntegral.integral_mono_on hb
        ((hw.mul (hf.pow 4)).intervalIntegrable ..) ((hw.mul continuous_const).intervalIntegrable ..)
        (fun t ht => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hf0 t) (hbound t ht) 4) (hw0 t))
      _ ≤ _ := by
        rw [intervalIntegral.integral_mul_const]
        exact mul_le_mul_of_nonneg_right hmass (by positivity)
  have hd := ingham_sum_translated_detectors_le him hf hg hf0 hg0 hdet
  have he := heq (fun t => f t*g t)
  simp only [←mul_assoc] at he
  change _≤∫ t in -b..b,w t*f t*g t at hd
  exact (hd.trans_eq he.symm).trans (hh.trans (by gcongr))

theorem solve_detector {A B C R V F : ℝ} (hA : 0<A) (hB : 0<B) (hC : 0≤C)
    (hR : 0<R) (hV : 0<V) (hF : 0<F)
    (h : R*V ≤ (π*R*F^4)^(1/4:ℝ)*((5:ℝ)^(3/4:ℝ)*
      ((A*B)^(1/2:ℝ)*(π*R)^(1/4:ℝ)+(A*C)^(1/6:ℝ)*(π*R)^(7/12:ℝ)))) :
    R ≤ A*B*(40*F/V)^2 + A*C*(40*F/V)^6 := by
  let W := V/(40*F)
  have hw : 0<W := by unfold W; positivity
  have hr : R ≤ π*R := le_mul_of_one_le_left hR.le (by linarith [Real.pi_gt_three])
  have hr0 := hR.trans_le hr
  by_contra! bad
  have step {Y : ℝ} (i : ℕ) (hy : 0≤Y) (hY : Y*(40*F/V)^i < R) :
      Y ≤ (π*R)*W^i := by
    rw [show 40*F/V=W⁻¹ by unfold W; rw [inv_div],inv_pow,←div_eq_mul_inv] at hY
    exact (div_le_iff₀ (by positivity : 0<W^i)).mp (hY.le.trans hr)
  have a := step (Y:=A*B) 2 (by positivity)
    (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) bad)
  have b := step (Y:=A*C) 6 (by positivity)
    (lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) bad)
  have pow {x y : ℝ} (hx : 0<x) (hy : 0<y) (k : ℕ) (s : ℝ) (id : (k:ℝ)*s=1) :
      (x*y^k)^s = x^s*y := by
    rw [Real.mul_rpow hx.le (by positivity),←Real.rpow_natCast_mul hy.le,id,Real.rpow_one]
  have id {e d : ℝ} (ed : e+d=3/4) :
      ((π*R)^e*W)*(π*R)^d=(π*R)^(3/4:ℝ)*W := by
    rw [mul_right_comm,←Real.rpow_add hr0,ed]
  have lim : (5:ℝ)^(3/4:ℝ) ≤ 5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤5)
      (by norm_num : (3/4:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have aux : R*V ≤ (π*R*F^4)^(1/4:ℝ)*(5*
      (((π*R)*W^2)^(1/2:ℝ)*(π*R)^(1/4:ℝ)+((π*R)*W^6)^(1/6:ℝ)*(π*R)^(7/12:ℝ))) :=
    h.trans (by gcongr)
  rw [pow hr0 hF 4 _ (by norm_num),pow hr0 hw 2 _ (by norm_num),
    pow hr0 hw 6 _ (by norm_num),id (e:=1/2) (by norm_num),id (e:=1/6) (by norm_num)] at aux
  have t : (π*R)^(1/4:ℝ)*(π*R)^(3/4:ℝ)=π*R := by
    rw [←Real.rpow_add hr0,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one]
  have r : R*V ≤ π*R*V/4 := by
    apply aux.trans_eq
    unfold W
    field_simp
    linarith only [t]
  nlinarith only [r,mul_lt_mul_of_pos_right Real.pi_lt_four (mul_pos hR hV)]

#print axioms bounded_detector
#print axioms solve_detector
end LocalLegendre.Hybrid
