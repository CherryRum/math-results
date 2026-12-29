import Conjectures.Goldbach.DyadicCellShortPrimeFloor

/-! Parameterized form of the layer-cake and reflection arguments of
GoldbachPrincipalWeight and GoldbachZeroWeightConsequences in DyadicCellShortPrimeFloor.
The split height may be any fixed power below one third. -/
namespace LocalLegendre.ZeroDensity
open Filter Finset Set MeasureTheory GoldbachPrincipalWeight GoldbachZeroWeightConsequences
open GoldbachReflectedWeightBridge Vx V1l Vqx
open scoped Topology BigOperators Classical
noncomputable section

private theorem point_weight {x v A δ σ : ℝ} (hv : v < 1/3) (hx : 1 ≤ x) (hA : 0 ≤ A)
    (hscale : A ≤ x^v) (hδ : 0 ≤ δ) (hσ : σ ≤ 1-δ) :
    x^(σ-1)*A^(3*(1-σ)) ≤ x^(-(1-3*v)*δ) := by
  have hpos : 0 < x := by linarith
  calc _ ≤ x^(σ-1)*(x^v)^(3*(1-σ)) :=
             mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA hscale (by linarith)) (by positivity)
       _ = x^((1-3*v)*(σ-1)) := by
             rw [← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]; congr 1; ring
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by
             nlinarith only [mul_le_mul_of_nonneg_left hσ (show 0 ≤ 1-3*v by linarith)])

private theorem weighted_sum {v : ℝ} (hv : v < 1/3) {α : Type*} (F : Finset α) (β : α → ℝ)
    {X A C L δ : ℝ} (hX : 1 ≤ X) (hA : 0 ≤ A) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1/2)
    (hscale : A ≤ X^v)
    (hβ : ∀ i ∈ F, 1/2 ≤ β i ∧ β i ≤ 1-δ)
    (hdensity : ∀ σ : ℝ, 1/2 ≤ σ → σ ≤ 1-δ →
      ((F.filter (fun i => σ ≤ β i)).card : ℝ) ≤
        C * A ^ (3 * (1-σ)) * L^13) :
    (∑ i ∈ F, X ^ (β i - 1)) ≤
      C * L^13 * (1 + Real.log X) * X ^ (-(1-3*v)*δ) := by
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  have hab : (1/2 : ℝ) ≤ 1-δ := by linarith
  let f : ℝ → ℝ := fun σ => Real.log X * X ^ (σ - 1)
  let g : ℝ → ℝ := fun σ => f σ * ((F.filter (fun i => σ ≤ β i)).card : ℝ)
  let K := Real.log X * C * L^13 * X ^ (-(1-3*v)*δ)
  have hg_eq : g = fun σ => ∑ i ∈ F, (Iic (β i)).indicator f σ := by
    funext σ
    dsimp [g]
    simp only [Set.indicator, Set.mem_Iic]
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hgi : IntervalIntegrable g volume (1/2) (1-δ) := by
    rw [hg_eq]
    have hfi (i : α) : IntervalIntegrable ((Iic (β i)).indicator f)
        volume (1/2) (1-δ) := Vqa hXpos
    convert IntervalIntegrable.sum F (fun i _ => hfi i) using 1
    ext σ
    simp only [Finset.sum_apply]
  have hg_le (σ : ℝ) (hσ : σ ∈ Icc (1/2) (1-δ)) : g σ ≤ K := by
    have hwt := point_weight hv hX hA hscale hδ hσ.2
    have hcount := hdensity σ hσ.1 hσ.2
    dsimp [g,f,K]
    calc
      _ ≤ (Real.log X * X ^ (σ-1)) *
          (C * A ^ (3*(1-σ)) * L^13) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = (Real.log X * C * L^13) *
          (X ^ (σ-1) * A ^ (3*(1-σ))) := by ring
      _ ≤ (Real.log X * C * L^13) * X ^ (-(1-3*v)*δ) :=
        mul_le_mul_of_nonneg_left hwt (by positivity)
  have hint : (∫ σ in (1/2 : ℝ)..(1-δ), g σ) ≤
      Real.log X * C * L^13 * X ^ (-(1-3*v)*δ) := by
    have hi := intervalIntegral.integral_mono_on hab hgi
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => K) volume (1/2) (1-δ))
      hg_le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hmul := mul_le_mul_of_nonneg_right (show 1-δ-(1/2:ℝ) ≤ 1/2 by linarith) hK
    apply hi.trans
    dsimp [K] at hmul ⊢
    nlinarith
  have hF : F.filter (fun i => (1/2 : ℝ) ≤ β i) = F :=
    Finset.filter_eq_self.mpr (fun i hi => (hβ i hi).1)
  have hbase : (F.card : ℝ) * X ^ ((1/2:ℝ)-1) ≤
      C * L^13 * X ^ (-(1-3*v)*δ) := by
    have hc := hdensity (1/2) le_rfl hab
    rw [hF] at hc
    calc
      _ ≤ (C * A ^ (3*(1-(1/2:ℝ))) * L^13) * X ^ ((1/2:ℝ)-1) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (C * L^13) * (X ^ ((1/2:ℝ)-1) * A ^ (3*(1-(1/2:ℝ)))) := by ring
      _ ≤ (C * L^13) * X ^ (-(1-3*v)*δ) :=
        mul_le_mul_of_nonneg_left (point_weight hv hX hA hscale hδ hab) (by positivity)
  rw [V19e F β hXpos hβ]
  change (F.card : ℝ) * X ^ ((1/2:ℝ)-1) +
    (∫ σ in (1/2:ℝ)..(1-δ), g σ) ≤ _
  nlinarith


private theorem right_estimate (v : ℝ) (hv : v < 1/3) :
    ∃ C : ℝ, 0 < C ∧ ∀ X T η δ : ℝ,
      1 ≤ X → 2 ≤ T → 0 < η → 0 ≤ δ → δ ≤ 1/2 →
      1/η ≤ X^v →
      ∀ S : Finset V1o,
      (∀ c ∈ S, |c.val.1.im| ≤ T) →
      (∀ c ∈ S, 1/2 ≤ c.val.1.re ∧ c.val.1.re ≤ 1-δ) →
      (∑ c ∈ S, X ^ (c.val.1.re - 1)) ≤
        C * (Real.log T)^13 * (1 + Real.log X) *
          (max 1 (η*T)) ^ (3/2 : ℝ) * X ^ (-(1-3*v)*δ) := by
  obtain ⟨C, hC, hd⟩ := GoldbachPrincipalDensityThree.principal_density_three
  refine ⟨C, hC, ?_⟩
  intro X T η δ hX hT hη hδ hδhalf hscale S ht hβ
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hdensity (σ : ℝ) (hσ : 1/2 ≤ σ) (hσδ : σ ≤ 1-δ) :
      ((S.filter (fun c => σ ≤ c.val.1.re)).card : ℝ) ≤
        (C * (max 1 (η*T)) ^ (3/2 : ℝ)) *
          (1/η) ^ (3 * (1-σ)) * (Real.log T)^13 := by
    have hσ1 : σ ≤ 1 := by linarith
    have hb := hd T σ hT hσ hσ1
      (S.filter (fun c => σ ≤ c.val.1.re))
      (fun c hc => (Finset.mem_filter.mp hc).2)
      (fun c hc => ht c (Finset.mem_filter.mp hc).1)
    have hp := scaled_height_power (by linarith : 0 ≤ T) hη hσ hσ1
    calc
      _ ≤ C * T ^ (3 * (1-σ)) * (Real.log T)^13 := hb
      _ ≤ C * ((1/η) ^ (3 * (1-σ)) *
          (max 1 (η*T)) ^ (3/2 : ℝ)) * (Real.log T)^13 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp hC.le) (by positivity)
      _ = _ := by ring
  have hb := weighted_sum hv S (fun c => c.val.1.re)
    hX (show 0 ≤ 1/η by positivity)
    (show 0 ≤ C * (max 1 (η*T)) ^ (3/2 : ℝ) by positivity)
    hlog hδ hδhalf hscale hβ hdensity
  convert hb using 1; ring

private theorem log_decay {v : ℝ} (hv : v < 1/3) :
    ∃ A : ℕ, ∀ X : ℝ, 1 < X → 1 ≤ Real.log X →
      X^(-(1-3*v)*V2j A X) ≤ 1/(Real.log X)^18 := by
  have hpos : 0 < 1-3*v := by linarith
  obtain ⟨A,hA⟩ := exists_nat_ge (6/(1-3*v))
  refine ⟨A,?_⟩
  intro X hx hl
  have hxp : 0 < X := by linarith
  have hlp : 0 < Real.log X := by linarith
  have hcoef := (div_le_iff₀ hpos).mp hA
  have hid : X^(-(1-3*v)*V2j A X) = (Real.log X)^(-(1-3*v)*(3*(A+14:ℕ))) := by
    rw [Real.rpow_def_of_pos hxp, Real.rpow_def_of_pos hlp]
    congr 1
    unfold V2j
    push_cast
    field_simp
  calc _ = _ := hid
       _ ≤ (Real.log X)^(-(18:ℝ)) := by
             apply Real.rpow_le_rpow_of_exponent_le hl
             push_cast
             nlinarith only [hcoef,hpos]
       _ = _ := by rw [Real.rpow_neg hlp.le]; norm_num [one_div]

theorem height_bounds (v : ℝ) (hv : v < 1/3) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      4 ≤ X → 1 ≤ Real.log X → 2 ≤ X^v → X^v ≤ X →
      ((∀ S : Finset V1o,
        (∀ c ∈ S, |c.val.1.im| ≤ X^v) →
        (∑ c ∈ S, X^(c.val.1.re-1)) ≤ C/(Real.log X)^4) ∧
       (∀ T : ℝ, X^v ≤ T → T ≤ X →
        ∀ S : Finset V1o, (∀ c ∈ S, |c.val.1.im| ≤ T) →
        (∑ c ∈ S, X^(c.val.1.re-1)) ≤
          (C*(Real.log X)^14/(X^v*Real.sqrt (X^v)))*
            T*Real.sqrt T)) := by
  obtain ⟨A,hA⟩ := log_decay hv
  rcases right_estimate v hv with ⟨C₀, hC₀, hband⟩
  obtain ⟨Xz, hz⟩ := Vwg A
  obtain ⟨Xδ, hδ⟩ := eventually_atTop.1 (Vgn A)
  refine ⟨4*C₀, by positivity, max Xz Xδ, ?_⟩
  intro X hXX hX4 hL hV2 hVX
  have hXz : Xz ≤ X := (le_max_left _ _).trans hXX
  have hXδ : Xδ ≤ X := (le_max_right _ _).trans hXX
  obtain ⟨hXgt, _, hδ0, hδhalf⟩ := hδ X hXδ
  have hXp : 0 < X := by linarith
  have hLp : 0 < Real.log X := by linarith
  let V : ℝ := X^v
  have hVp : 0 < V := by dsimp [V]; positivity
  have hscale : 1/(1/V) ≤ X^v := by simp [V]
  have heta : 0 < 1/V := by positivity
  have hXsq : X ≤ X^2 := by nlinarith
  constructor
  · intro S hS
    have hr : ∀ F : Finset V1o,
        (∀ c ∈ F, |c.val.1.im| ≤ V) →
        (∀ c ∈ F, 1/2 ≤ c.val.1.re) →
        (∑ c ∈ F, X^(c.val.1.re-1)) ≤ 2*C₀/(Real.log X)^4 := by
      intro F ht hre
      have hcut : ∀ c ∈ F,
          1/2 ≤ c.val.1.re ∧ c.val.1.re ≤ 1-V2j A X := by
        intro c hc
        exact ⟨hre c hc, hz X hXz c ((ht c hc).trans (hVX.trans hXsq))⟩
      have hb := hband X V (1/V) (V2j A X) hXgt.le hV2 heta
        hδ0 hδhalf hscale F ht hcut
      have hmax : max 1 ((1/V)*V) = 1 := by
        rw [one_div, inv_mul_cancel₀ hVp.ne', max_self]
      rw [hmax, Real.one_rpow, mul_one] at hb
      have hdec := mul_le_mul_of_nonneg_left (hA X hXgt hL)
        (show 0 ≤ C₀*(Real.log V)^13*(1+Real.log X) by
          have : 0 ≤ Real.log V := Real.log_nonneg (by linarith : 1 ≤ V)
          positivity)
      replace hb := hb.trans hdec
      apply hb.trans
      calc
        C₀*(Real.log V)^13*(1+Real.log X)*(1/(Real.log X)^18) ≤
            (2*C₀*(Real.log X)^14)*(1/(Real.log X)^18) :=
          mul_le_mul_of_nonneg_right
            (log_factor_thirteen_le C₀ X V hC₀.le hL hV2 hVX) (by positivity)
        _ = 2*C₀/(Real.log X)^4 := by
          field_simp
    have hh := zeta_reflected_weight_bound X (2*C₀/(Real.log X)^4)
      hXgt.le (fun t => t ≤ V) S hS hr
    exact hh.trans_eq (by ring)
  · intro T hVT hTX S hS
    have hT2 : 2 ≤ T := hV2.trans hVT
    have hTp : 0 < T := by linarith
    have hratio : 1 ≤ T/V := (le_div_iff₀ hVp).mpr (by simpa using hVT)
    have hmax : max 1 ((1/V)*T) = T/V := by
      rw [show (1/V)*T=T/V by ring, max_eq_right hratio]
    have hr : ∀ F : Finset V1o,
        (∀ c ∈ F, |c.val.1.im| ≤ T) →
        (∀ c ∈ F, 1/2 ≤ c.val.1.re) →
        (∑ c ∈ F, X^(c.val.1.re-1)) ≤
          (2*C₀*(Real.log X)^14/(V*Real.sqrt V))*T*Real.sqrt T := by
      intro F ht hre
      have hb := hband X T (1/V) 0 hXgt.le hT2 heta (by norm_num)
        (by norm_num) hscale F ht (by
          intro c hc
          exact ⟨hre c hc, by simpa using c.property.1.2.1.le⟩)
      simp only [mul_zero, Real.rpow_zero, mul_one] at hb
      rw [hmax, ratio_three_halves T V hTp hVp] at hb
      apply hb.trans
      calc
        C₀*(Real.log T)^13*(1+Real.log X)*(T*Real.sqrt T/(V*Real.sqrt V)) ≤
            (2*C₀*(Real.log X)^14)*(T*Real.sqrt T/(V*Real.sqrt V)) :=
          mul_le_mul_of_nonneg_right
            (log_factor_thirteen_le C₀ X T hC₀.le hL hT2 hTX) (by positivity)
        _ = (2*C₀*(Real.log X)^14/(V*Real.sqrt V))*T*Real.sqrt T := by ring
    have hh := zeta_reflected_weight_bound X
      ((2*C₀*(Real.log X)^14/(V*Real.sqrt V))*T*Real.sqrt T)
      hXgt.le (fun t => t ≤ T) S hS hr
    exact hh.trans_eq (by dsimp [V]; ring)


/-- The saving available by summing absolute values at a height x^v
when the density exponent is c(1-σ). -/
theorem density_power_lt_one_iff {x v c σ : ℝ} (hx : 1 < x) (hσ : σ < 1) :
    x^(σ-1)*(x^v)^(c*(1-σ)) < 1 ↔ c*v < 1 := by
  have hp : 0 < x := by linarith
  rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  rw [show σ-1+v*(c*(1-σ))=(c*v-1)*(1-σ) by ring,
    ← Real.rpow_zero x,Real.rpow_lt_rpow_left_iff hx]
  simp only [Real.rpow_zero]
  have h : 0 < 1-σ := by linarith
  constructor
  · intro hb
    by_contra! hv
    exact hb.not_ge (mul_nonneg (by linarith) h.le)
  · intro hv
    exact mul_neg_of_neg_of_pos (by linarith) h

#print axioms density_power_lt_one_iff
#print axioms height_bounds
end
end LocalLegendre.ZeroDensity
