import Conjectures.Goldbach.LocalLegendreLocalityBasics
import Conjectures.Goldbach.LocalLegendreRunFifthPlan

/-! Balance detector length at absolute height T against the diameter of a translated window. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 2500000


def width (N : ℝ) : ℝ := N^(80025/100000:ℝ)

structure Scales (N T : ℝ) : Prop where
  base : 1 ≤ N
  slack : 2 ≤ N^(1/10000:ℝ)
  lo : width N ≤ T
  hi : T ≤ N^(1+RunQuarter.e)

theorem width_one {N : ℝ} (h : 1 ≤ N) : 1 ≤ width N :=
  Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 80025/100000)

theorem weaken {N T : ℝ} (h : Scales N T) : RunQuarter.Scales N T :=
  ⟨h.base,h.slack,(Real.rpow_le_rpow_of_exponent_le h.base
    (show (741/1000:ℝ) ≤ 80025/100000 by norm_num)).trans h.lo,h.hi⟩

#print axioms width_one
#print axioms weaken
end LocalLegendre.RunFifth
end

/-! Convert a plan in real logarithms to exact integral powers, uniformly in the height. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def suitable (N : ℝ) (M : ℕ) (d : ℝ) : Prop :=
  ∃ (k l : ℕ) (p q : ℝ), k ≤ 20000 ∧ l ≤ 20000 ∧ (fits p q d ∨ (centralPair p q d ∧ k=2)) ∧
    (((2*M)^k:ℕ):ℝ) = N^p ∧ (((2*M)^l:ℕ):ℝ) = N^q

open RunQuarter (block_scale)

def joint (N : ℝ) (M : ℕ) (d : ℝ) : Prop :=
  249/1000 ≤ d ∧ ∃ k : ℕ, k ≤ 4 ∧ N^(8042/10000:ℝ) ≤ (((2*M)^k:ℕ):ℝ) ∧
    (((2*M)^k:ℕ):ℝ) ≤ N^(1983/2000:ℝ)

theorem choose {N T : ℝ} {M : ℕ} (h : Scales N T)
    (l : T^(1/10000:ℝ) ≤ 2*M) (r : (M:ℝ) ≤ T^(51/100:ℝ)) (d : ℝ) :
    suitable N M d ∨ joint N M d ∨
      ∃ a : ℝ, 1983/4000 ≤ a ∧ a ≤ 511/1000 ∧ 2*(M:ℝ) = N^a := by
  obtain ⟨a,i,j,u⟩ := block_scale (weaken h) l (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 2))
  have n := h.base
  have powers (k : ℕ) : (((2*M)^k:ℕ):ℝ) = N^((k:ℝ)*a) := by
    push_cast
    rw [u,mul_comm (k:ℝ),Real.rpow_mul_natCast (zero_le_one.trans n)]
  rcases le_total a (1983/4000) with small|large
  · rcases route_exists i small with ⟨k,m,b,c,e⟩|⟨k,b,c,e,nk⟩
    · exact Or.inl ⟨k,m,_,_,b,c,Or.inl (Or.inl e),powers k,powers m⟩
    rcases le_total d (249/1000) with x|x
    · exact Or.inl ⟨k,k,_,_,by omega,by omega,Or.inl (Or.inr ⟨⟨rfl,c,e⟩,Or.inl x⟩),powers k,powers k⟩
    rcases le_total (k*a) (8042/10000) with w|w
    · rcases le_total d (2565/10000) with y|y
      · exact Or.inl ⟨k,k,_,_,by omega,by omega,Or.inr ⟨⟨rfl,c,w,x,y⟩,nk.resolve_right (by linarith)⟩,powers k,powers k⟩
      exact Or.inl ⟨k,k,_,_,by omega,by omega,Or.inl (Or.inr ⟨⟨rfl,c,e⟩,Or.inr ⟨w,y⟩⟩),powers k,powers k⟩
    exact Or.inr (Or.inl ⟨x,k,b,(Real.rpow_le_rpow_of_exponent_le n w).trans_eq (powers k).symm,
      (powers k).trans_le (Real.rpow_le_rpow_of_exponent_le n e)⟩)
  exact Or.inr (Or.inr ⟨a,large,j,u⟩)

theorem logs {p q N T d : ℝ} (h : Scales N T) (f : fits p q d ∨ centralPair p q d) :
    1+log (N^p) ≤ 5*(1+log T) ∧ 1+log (N^q) ≤ 5*(1+log T) := by
  have n := h.base
  have np := zero_lt_one.trans_le n
  have w := Real.log_le_log (by unfold width; positivity) h.lo
  have g : p ≤ 2 ∧ q ≤ 2 := by
    rcases f with (⟨i,j,k,l⟩|⟨⟨i,j,k⟩,_⟩)|⟨i,j,k,_⟩ <;> constructor <;> linarith
  unfold width at w
  rw [Real.log_rpow np] at w
  rw [Real.log_rpow np,Real.log_rpow np]
  have a := Real.log_nonneg n
  constructor <;> linarith only [a,w,mul_le_mul_of_nonneg_right g.1 a,mul_le_mul_of_nonneg_right g.2 a]

#print axioms choose
#print axioms logs
end LocalLegendre.RunFifth
end

/-! Monotonicity converts the affine tests into a bound on the two sampling costs. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

open RunTwoScale (rateAt cost cost_nonneg)

open RunQuarter (tariff_bound)

theorem mixed_cost {N T p q σ : ℝ} (h : Scales N T) (s : σ ∈ Set.Icc (575/1000:ℝ) (84/100))
    (f : fits p q (1-σ)) :
    cost (width N) (N^p) σ * cost T (N^q) σ ≤ N^(39975/10000*(1-σ)) := by
  have n := h.base
  have np := zero_lt_one.trans_le n
  have b : (T:ℝ) ≤ N^(100001/100000:ℝ) := by
    convert h.hi using 2
    unfold RunQuarter.e
    norm_num
  have l := tariff_bound n (le_refl (N^(80025/100000:ℝ))) p (1-σ)
  have r := tariff_bound n b q (1-σ)
  rw [sub_sub_cancel] at l r
  apply (mul_le_mul l r (cost_nonneg (by positivity) _) (by positivity)).trans
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le n
    (ledger f (by linarith [s.2]) (by linarith [s.1]))

#print axioms mixed_cost
end LocalLegendre.RunFifth
end

/-! Use different integral powers of one polynomial to count a local subset and its entire parent set. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

open LocalLegendre.Locality (pay pos_e)
open RunQuarter (power_bound)
open RunTwoScale (cost cost_nonneg)

open RunQuarter (tariff_bound)

def Critical (N : ℝ) (M : ℕ) (σ : ℝ) : Prop :=
  7435/10000 ≤ σ ∧ σ ≤ 751/1000 ∧
  N^(7964/10000:ℝ) ≤ (((2*M)^2:ℕ):ℝ) ∧ (((2*M)^2:ℕ):ℝ) ≤ N^(8042/10000:ℝ)

theorem split_count {H : ℝ} (p : 0 < H) :
    ∀ᶠ N : ℝ in atTop, ∀ {T M : ℕ} {σ u : ℝ} {S Z : Finset ℂ} {A : ℕ → ℂ},
      Scales N T → 1 ≤ M → suitable N M (1-σ) → σ ∈ Set.Icc (575/1000:ℝ) (84/100) →
      (∀ n, ‖A n‖ ≤ n.divisors.card) → (∀ n, n < M → A n = 0) →
      (∀ z ∈ Z,z.re ∈ Set.Icc σ (σ+1) ∧ (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
      (∀ v : ℝ, ((Z.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ H*(1+log T)) →
      (∀ z ∈ Z,1/(64*(1+log T)) ≤ ‖dirichletPoly A (2*M) z‖) →
      S ⊆ Z → (∀ z ∈ S, u ≤ z.im ∧ z.im ≤ u+width N) →
      (S.card:ℝ)*Z.card ≤ N^(39975/10000*(1-σ)+2*Locality.e) ∨
        (Critical N M σ ∧ N^(5925/10000:ℝ) < Z.card ∧
          N^(381/1000:ℝ) < S.card ∧ (S.card:ℝ) ≤ N^(413/1000:ℝ)) := by
  obtain ⟨m,D,d,g⟩ := power_bound 20000 p
  filter_upwards [pay m d] with N b T M σ u S Z A h l mid s c r z unit big sub win
  obtain ⟨k,j,x,y,e,v,f,i,rwP⟩ := mid
  have n := h.base
  have np := zero_lt_one.trans_le n
  have tp := (width_one n).trans h.lo
  have t : 1 ≤ T := Nat.cast_le.mp (by simpa only [Nat.cast_one] using tp : ((1:ℕ):ℝ) ≤ T)
  have pp : 0 < N^x := by positivity
  have tlog := Real.log_nonneg tp
  have q : σ ∈ Set.Icc (1/2:ℝ) 1 := ⟨by linarith [s.1],by linarith [s.2]⟩
  have lg := logs h (f.imp_right And.left)
  have short := g t l e q (width_one n) h.lo (by rw [i];exact lg.1) A c r S
    (fun x i => ⟨(z x (sub i)).1,win x i⟩)
    (fun v => (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans (unit v))
    (fun x i => big x (sub i))
  have long := g (u:=T) t l v q tp le_rfl (by rw [rwP];exact lg.2)
    A c r Z (fun x i => ⟨(z x i).1,(z x i).2.1,by linarith only [(z x i).2.2]⟩) unit big
  rw [rwP] at long
  rw [i] at short
  have l₀ := cost_nonneg (W:=width N) pp.le σ
  have l₁ := cost_nonneg (W:=(T:ℝ)) (Real.rpow_nonneg np.le y) σ
  have fee := b tp h.hi
  have small := short.trans (mul_le_mul_of_nonneg_right fee l₀)
  have large := long.trans (mul_le_mul_of_nonneg_right fee l₁)
  rcases f with good|⟨gap,keq⟩
  · left
    apply (mul_le_mul small large (Nat.cast_nonneg _) (by positivity)).trans
    rw [mul_mul_mul_comm,← Real.rpow_add np,←two_mul,
      mul_comm, Real.rpow_add np (39975/10000*(1-σ))]
    exact mul_le_mul_of_nonneg_right (mixed_cost h s good) (by positivity)
  have inequalities := central_rate gap
  have aux := tariff_bound n (le_refl (N^(80025/100000:ℝ))) x (1-σ)
  rw [sub_sub_cancel] at aux
  have localBound := small.trans (mul_le_mul_of_nonneg_left aux (by positivity))
  rcases le_or_gt (Z.card:ℝ) (N^(5925/10000:ℝ)) with right|right
  · left
    apply (mul_le_mul localBound right (Nat.cast_nonneg _) (by positivity)).trans
    rw [←Real.rpow_add np,←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith only [inequalities.1,pos_e])
  rcases lt_or_ge (N^(381/1000:ℝ)) (S.card:ℝ) with upper|left
  · right
    refine ⟨?_,right,upper,localBound.trans ?_⟩
    · subst k
      rw [Critical,i]
      obtain ⟨_,x₀,x₁,l₀,l₁⟩ := gap
      exact ⟨by linarith,by linarith,Real.rpow_le_rpow_of_exponent_le n x₀,
        Real.rpow_le_rpow_of_exponent_le n x₁⟩
    rw [←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n (ceiling_rate gap)
  left
  have bound : (T:ℝ) ≤ N^(100001/100000:ℝ) := by
    convert h.hi using 2
    unfold RunQuarter.e
    norm_num
  have aux := tariff_bound n bound y (1-σ)
  rw [sub_sub_cancel] at aux
  have w := large.trans (mul_le_mul_of_nonneg_left aux (by positivity))
  apply (mul_le_mul left w (Nat.cast_nonneg _) (by positivity)).trans
  rw [←Real.rpow_add np,←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le n (by linarith only [inequalities.2,pos_e])

#print axioms split_count
end LocalLegendre.RunFifth
