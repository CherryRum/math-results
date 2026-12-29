import Conjectures.Goldbach.LocalLegendreRunFifthGrid

/-! A wide-cell bound for the critical dyadic lengths by elimination of positive off-diagonal correlations. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify hiding edge
namespace LocalLegendre.RunFifth.Grid
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

open RunShiftGrid hiding span time_grid grid_fits slots sizes tax_bound fee price compare short full saving alternative excess critical drift obstruction loss extract
open RunQuarter (Scales smallX limit)
open Locality (pay)
variable {N a d u H v : ℝ} {T i : ℕ}

theorem saving (b : 1983/4000 ≤ a) (c : a ≤ 511/1000)
    (h : d ∈ Set.Icc (16/100:ℝ) (425/1000)) :
    4*a*d - 41/1000 + RunQuarter.tariff (100001/100000) (2*a) d ≤ 3992/1000*d := by
  obtain ⟨l,r⟩ := h
  have g := RunTwoScale.rate_mean (1-d)
  unfold RunQuarter.tariff
  rw [add_max]
  apply max_le
  · linarith only [r,mul_le_mul_of_nonneg_right c (by linarith : 0 ≤ d)]
  have e := mul_le_mul_of_nonneg_right g (by linarith : 0 ≤ a)
  rcases le_total d (1/4) with x|x
  · linarith only [l,x,e,mul_le_mul_of_nonpos_right b (by linarith : 8*d-2 ≤ 0)]
  linarith only [r,e,mul_le_mul_of_nonneg_right c (by linarith : 0 ≤ 8*d-2)]

theorem full (h : 0 < H) :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a d : ℝ} {Z : Finset ℂ},
    Regime N T i a → d ∈ Set.Icc (16/100:ℝ) (425/1000) →
    (∀ z ∈ Z, 1-d ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
    (∀ v : ℝ, ((Z.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ H*(1+log T)) →
    (∀ z ∈ Z, peak T i z) → (Z.card:ℝ) ≤ N^(tariff a d + Locality.e) := by
  obtain ⟨m,C,c,k⟩ := RunQuarter.power_bound 2 h
  filter_upwards [pay m c] with N y T i a d Z r dep box unit large
  have n := r.scales.base
  have np := zero_lt_one.trans_le n
  have tp := (RunQuarter.width_one n).trans r.scales.lo
  have en : (((2*2^i)^2:ℕ):ℝ) = N^(2*a) := by
    change ((edge i^2:ℕ):ℝ) = _
    rw [Nat.cast_pow,r.power,mul_comm (2:ℝ),Real.rpow_mul np.le,Real.rpow_two]
  have j : N^(2*a) ≤ N^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith [r.hi])
  have t := norm_inghamRieszCoeff (by unfold limit;positivity : 0 < limit T) (smallX T)
  have b := RunTandem.block_coeff t (smallX T) ⌊limit T⌋₊ i
  have g := k (T := T) (M := 2^i) (k := 2) (σ := 1-d) (u := T)
    (by exact_mod_cast tp) (Nat.one_le_pow _ _ (by decide)) le_rfl
    (by constructor <;> linarith [dep.1,dep.2]) tp le_rfl
    (by rw [en];exact log_control r (by positivity) j) _ b.1 b.2 Z
    (fun z s => by
      obtain ⟨a,b,c,e⟩ := box z s
      exact ⟨⟨a,by linarith [dep.2]⟩,c,by linarith⟩) unit large
  rw [en] at g
  have tr : (T:ℝ) ≤ N^(100001/100000:ℝ) := by
    convert r.scales.hi using 2
    unfold RunQuarter.e
    norm_num
  rw [add_comm (tariff a d),Real.rpow_add np]
  exact g.trans (mul_le_mul (y tp r.scales.hi) (RunQuarter.tariff_bound n tr _ d)
    (RunTwoScale.cost_nonneg (by positivity) _) (by positivity))

open private unit_interval_zero_count from AnalyticNumberTheory.PrimeDistribution.HuxleyDensity

theorem alternative :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a d u : ℝ} {S Z : Finset ℂ},
    Regime N T i a → d ∈ Set.Icc (16/100:ℝ) (425/1000) →
    (∀ z ∈ Z, riemannZeta z=0 ∧ 1-d ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
    (∀ z ∈ Z, peak T i z) →
    S ⊆ Z → (∀ z ∈ S, u ≤ z.im ∧ z.im ≤ u+span N) →
    (S.card:ℝ)*Z.card ≤ N^(3992/1000*d+Locality.e) ∨
      ∃ v ∈ Set.Icc (T:ℝ) (2*T), obstruction N a v T i := by
  obtain ⟨K,hK,k⟩ := unit_interval_zero_count
  filter_upwards [short hK,full hK] with N step whole T i a d u S Z r dep box peaks sub win
  have n := r.scales.base
  have p := zero_lt_one.trans_le n
  have t : 1 ≤ T := by exact_mod_cast (RunQuarter.width_one n).trans r.scales.lo
  have unit := k t (by linarith [dep.2] : 1/2 ≤ 1-d) Z box
  have f := whole r dep (fun z j => (box z j).2) unit peaks
  rcases S.eq_empty_or_nonempty with e|⟨y,j⟩
  · left
    rw [e,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have v (z : ℂ) (j : z ∈ S) :
      |z.re| ≤ 1 ∧ 1-d ≤ z.re ∧ max u (T:ℝ) ≤ z.im ∧ z.im ≤ max u (T:ℝ)+span N := by
    obtain ⟨_,l,h,g,_⟩ := box z (sub j)
    exact ⟨abs_le.mpr ⟨by linarith [dep.2],h.le⟩,l,max_le (win z j).1 g,
      (win z j).2.trans (add_le_add_left (le_max_left ..) _)⟩
  have c := step r v (fun w => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans (unit w))
    (fun z m => peaks z (sub m))
  rcases c with b|b
  · left
    apply (mul_le_mul b f (Nat.cast_nonneg _) (by positivity)).trans
    rw [←Real.rpow_add p,←add_assoc]
    exact Real.rpow_le_rpow_of_exponent_le n (add_le_add_left (saving r.lo r.hi dep) _)
  exact Or.inr ⟨max u T, ⟨le_max_right ..,(v y j).2.2.1.trans (box y (sub j)).2.2.2.2⟩,b⟩

open RunTandem (Room slack)
theorem loss (n : Room N) (a : ℝ) :
    (2*drift N)^2 * bound N a ≤ target N a / 4 ∧
    12*quota N a * bound N a ≤ depth N a * target N a := by
  have v := n.base
  have np := zero_lt_one.trans_le v
  have w := n.big
  unfold drift bound target quota
  unfold slack at *
  constructor
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    calc
      _ = 32 * N^(-12/100*2 + 1/10000 + 2*a) := by
        rw [Real.rpow_add np,Real.rpow_add np,Real.rpow_mul np.le (-12/100) 2,Real.rpow_two]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : 32 ≤ N^(1/10000:ℝ)) (by positivity)
      _ ≤ _ := by
        rw [←Real.rpow_add np]
        exact Real.rpow_le_rpow_of_exponent_le v (by linarith)
  calc
    _ = (depth N a:ℝ) * (24 * N^(-43/1000+1/10000+2*a)) := by
      rw [Real.rpow_add np,Real.rpow_add np]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (mul_le_mul_of_nonneg_right (by linarith : 24 ≤ N^(1/10000:ℝ))
        (by positivity : 0 ≤ N^(-43/1000+1/10000+2*a))).trans
      rw [←Real.rpow_add np]
      exact Real.rpow_le_rpow_of_exponent_le v (by linarith)

theorem extract (n : RunTandem.Room N) (g : Regime N T i a)
    (o : obstruction N a u T i) : cluster N a u T i := by
  obtain ⟨l,r,x,t,v,h⟩ := o
  have j := quota_pos g
  have p := zero_lt_one.trans_le n.base
  have c : 0 ≤ bound N a := by unfold bound RunTandem.slack;positivity
  obtain ⟨s,m⟩ := loss n a
  exact ⟨l,r,x,t,v,j,many x (by unfold target;positivity) j c s m (reserve N a)
    (fun _ => by unfold reserve;positivity) (total_reserve n g) (counts n g x v) h⟩

theorem excess :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a d u : ℝ} {S Z : Finset ℂ},
    Regime N T i a → d ∈ Set.Icc (16/100:ℝ) (425/1000) →
    (∀ z ∈ Z, riemannZeta z=0 ∧ 1-d ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
    (∀ z ∈ Z, peak T i z) →
    S ⊆ Z → (∀ z ∈ S, u ≤ z.im ∧ z.im ≤ u+span N) →
    N^(3992/1000*d+Locality.e) < (S.card:ℝ)*Z.card →
    ∃ v ∈ Set.Icc (T:ℝ) (2*T), cluster N a v T i := by
  filter_upwards [alternative, RunTandem.room] with N alt n T i a d u S Z g e y f sub w h
  obtain ⟨v,k,o⟩ := (alt g e y f sub w).resolve_left (not_le.mpr h)
  exact ⟨v,k,extract n g o⟩

theorem critical :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a d u : ℝ} {S Z : Finset ℂ},
    Regime N T i a → d ∈ Set.Icc (16/100:ℝ) (425/1000) →
    (∀ z ∈ Z, riemannZeta z=0 ∧ 1-d ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
    (∀ z ∈ Z, peak T i z) →
    S ⊆ Z → (∀ z ∈ S, u ≤ z.im ∧ z.im ≤ u+span N) →
    N^(3992/1000*d+Locality.e) < (S.card:ℝ)*Z.card →
    ∃ v ∈ Set.Icc (T:ℝ) (2*T), ∃ l r : ℕ, 1 ≤ l ∧ 2^i ≤ l*smallX T ∧ r ≤ edge i ∧
      1 ≤ quota N a ∧ ∃ J : Finset ℕ, quota N a < J.card ∧
        ∀ h ∈ J, quota N a ≤ h ∧ h < depth N a ∧ test N a v h < corr l r h v := by
  filter_upwards [excess, RunTandem.room] with N x n T i a d u S Z g e y f sub w h
  obtain ⟨v,k,l,r,p,m,t,z,b⟩ := x g e y f sub w h
  obtain ⟨lo,hi⟩ := height g k
  refine ⟨v,k,l,r,p,m,t,z,_,b,?_⟩
  intro j ij
  obtain ⟨jD,jp,u⟩ := mem_filter.mp ij
  have pos : 1 ≤ j := by exact_mod_cast z.trans jp
  refine ⟨jp,mem_range.mp jD,lt_of_le_of_lt ?_ u⟩
  unfold test
  rw [mul_add,add_comm]
  exact add_le_add (high_frequency n g hi) (low_frequency n g lo pos)

open RunCurveBox (no_excess)
theorem critical_count :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a d u : ℝ} {S Z : Finset ℂ},
    Regime N T i a → d ∈ Set.Icc (16/100:ℝ) (425/1000) →
    (∀ z ∈ Z, riemannZeta z=0 ∧ 1-d ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
    (∀ z ∈ Z, peak T i z) →
    S ⊆ Z → (∀ z ∈ S, u ≤ z.im ∧ z.im ≤ u+span N) →
    (S.card:ℝ)*Z.card ≤ N^(3992/1000*d+Locality.e) := by
  filter_upwards [critical,RunTandem.room] with N z n T i a d u S Z g e y f sub w
  by_contra! j
  obtain ⟨v,k,l,r,p,m,t,b,J,c,o⟩ := z g e y f sub w j
  have jpos : 0 < (J.card:ℝ) := lt_of_lt_of_le zero_lt_one (b.trans c.le)
  obtain ⟨h,x⟩ := card_pos.mp (show 0 < J.card by exact_mod_cast jpos)
  obtain ⟨d₁,d₂,ex⟩ := o h x
  exact ex.not_ge (no_excess n g k p m t (by exact_mod_cast b.trans d₁) d₂.le)

#print axioms saving
#print axioms full
#print axioms alternative
#print axioms loss
#print axioms extract
#print axioms excess
#print axioms critical
#print axioms critical_count
end LocalLegendre.RunFifth.Grid
