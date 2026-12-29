import Conjectures.Goldbach.LocalLegendreRunCurveBoxResult

/-! Keep the product-difference depth, widen the height cells and verify their angular error directly. -/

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

def span (N : ℝ) := N^(80025/100000:ℝ)
def drift (N : ℝ) := N^(-12/100:ℝ)
def obstruction (N a u : ℝ) (T i : ℕ) :=
  ∃ l r : ℕ, 1 ≤ l ∧ 2^i ≤ l*smallX T ∧ r ≤ edge i ∧
    N^(2*a-42/1000) * (depth N a:ℝ)^2 < pairSum l r (depth N a) u (drift N)

theorem time_grid (n : 1 ≤ N) :
    ((⌊span N⌋₊+1:ℕ):ℝ) ≤ 2*N^(80025/100000:ℝ) := by
  have j : 1 ≤ span N := Real.one_le_rpow n (by norm_num)
  have t := Nat.floor_le (zero_le_one.trans j)
  push_cast
  unfold span at *
  linarith

theorem grid_fits (r : Regime N T i a) :
    0 ≤ drift N ∧ drift N ≤ 1/2 ∧
    ((⌊span N⌋₊+1:ℕ):ℝ)*depth N a * (smallX T:ℝ)^2 ≤ drift N * ((2^i:ℕ):ℝ)^2 := by
  have n := r.scales.base
  have np := zero_lt_one.trans_le n
  have w := r.scales.slack
  have g : 2 ≤ N^(12/100:ℝ) := w.trans (Real.rpow_le_rpow_of_exponent_le n (by norm_num))
  refine ⟨Real.rpow_nonneg np.le _,?_,?_⟩
  · unfold drift
    rw [show (-12/100:ℝ)=-(12/100) by norm_num,Real.rpow_neg np.le,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) g
  have j := (depth_est r).2.1
  have x := (short_x r).2.1
  have f := r.power
  unfold edge at f
  push_cast at f
  have y : ((2^i:ℕ):ℝ) = N^a/2 := by push_cast;linarith
  rw [y,div_pow]
  apply (mul_le_mul (mul_le_mul (time_grid n) j (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) x 2) (by positivity) (by positivity)).trans
  unfold drift
  rw [←mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ)<2^2)]
  have t : (8:ℝ) ≤ N^(3/10000:ℝ) := by
    have g := pow_le_pow_left₀ (by norm_num) w 3
    rw [←Real.rpow_mul_natCast np.le] at g
    convert g using 1 <;> norm_num
  calc
    _ = 8*N^(80025/100000+(2*a-925/1000)+2/10000*2) := by
      rw [Real.rpow_add np,Real.rpow_add np,Real.rpow_mul np.le,Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right t (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_add np,←Real.rpow_mul_natCast np.le,←Real.rpow_add np]
      exact Real.rpow_le_rpow_of_exponent_le n (by push_cast;linarith)

def slots (N : ℝ) := ⌊span N⌋₊ + 1

theorem sizes (r : Regime N T i a) :
    (slots N:ℝ) ≤ length N a i ∧ (length N a i:ℝ) ≤ 2*N^(2*a) ∧
    (length N a i:ℝ) ≤ N^2 := by
  have n := r.scales.base
  have np := zero_lt_one.trans_le n
  have v : (length N a i:ℝ) = N^(2*a)+(depth N a:ℝ) := by
    rw [length,Nat.cast_add,Nat.cast_mul,r.power,←Real.rpow_add np,two_mul]
  have p : 2*N^(80025/100000:ℝ) ≤ N^(2*a) := by
    apply (mul_le_mul_of_nonneg_right r.scales.slack (by positivity : 0 ≤ N^(80025/100000:ℝ))).trans
    rw [←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n (by linarith [r.lo])
  have t : (length N a i:ℝ) ≤ 2*N^(2*a) := by
    have g := (depth_est r).2.1.trans (Real.rpow_le_rpow_of_exponent_le n
      (show 2*a-925/1000 ≤ 2*a by linarith))
    linarith
  refine ⟨(time_grid n).trans (p.trans (by rw [v];exact le_add_of_nonneg_right (by positivity))),t,?_⟩
  apply t.trans
  apply (mul_le_mul_of_nonneg_right r.scales.slack (by positivity : 0 ≤ N^(2*a))).trans
  rw [← Real.rpow_add np,← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le n (by linarith [r.hi])

theorem tax_bound (r : Regime N T i a) :
    tax (slots N) (length N a i) ≤ unitTax * (1+log T)^4 * N^(2*a) := by
  obtain ⟨e,f,t⟩ := sizes r
  have n := r.scales.base
  have k := zero_lt_one.trans_le n
  have p : 0 < (length N a i:ℝ) := lt_of_lt_of_le (by unfold slots; positivity) e
  have w : 1 ≤ (length N a i:ℝ) := le_trans (by unfold slots;push_cast;linarith [Nat.cast_nonneg (α := ℝ) ⌊span N⌋₊]) e
  have z := log_nonneg w
  have g := log_control r p t
  have b : 2*(slots N:ℝ)+2*π*length N a i ≤ (2+2*π)*(2*N^(2*a)) := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (e.trans f) (by norm_num))
      (mul_le_mul_of_nonneg_left f (by positivity))
  unfold tax unitTax
  apply (mul_le_mul (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 9))
    (pow_le_pow_left₀ (by positivity) g 4) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

def fee (N a H : ℝ) (T i : ℕ) :=
  cost (smallX T) i (depth N a) (span N) (H*(1+log T))

theorem price (h : 0 < H) :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a : ℝ}, Regime N T i a →
      fee N a H T i * (64*(1+log T))^4 ≤ N^(2*a+1/1000) := by
  have k : 0 < budget H := by unfold budget unitTax; positivity
  filter_upwards [pay 9 k] with N u T i a r
  have n := r.scales.base
  have p := zero_lt_one.trans_le n
  have t := (RunQuarter.width_one n).trans r.scales.lo
  have v := log_nonneg t
  have x := (short_x r).2.1
  have y := tax_bound r
  have f := u t r.scales.hi
  change 2*(H*(1+log T))*(72*(smallX T:ℝ))^4 * (1296*tax (slots N) (length N a i)) *
    (64*(1+log T))^4 ≤ _
  have q := tax_nn (slots N) (length N a i)
  have g := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left x
    (by norm_num : (0:ℝ) ≤ 72)) 4
  calc
    _ ≤ 2*(H*(1+log T))*(72*N^(2/10000:ℝ))^4 *
        (1296*(unitTax*(1+log T)^4*N^(2*a))) * (64*(1+log T))^4 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left g (by positivity))
        (mul_le_mul_of_nonneg_left y (by norm_num)) (by positivity) (by positivity)
    _ = budget H * (1+log T)^9 * ((N^(2/10000:ℝ))^4 * N^(2*a)) := by unfold budget; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right f (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_mul_natCast p.le,← Real.rpow_add p,←Real.rpow_add p]
      exact Real.rpow_le_rpow_of_exponent_le n (by unfold Locality.e;push_cast;linarith)

theorem compare {s : ℝ} (r : Regime N T i a)
    (price : fee N a H T i * (64*(1+log T))^4 ≤ N^(2*a+1/1000))
    (bound : s * ((edge i:ℝ)^(1-d) * level T)^4 * (depth N a:ℝ)^2 ≤
      fee N a H T i * (N^(2*a-42/1000) * (depth N a:ℝ)^2)) :
    s ≤ N^(4*a*d-41/1000) := by
  have p := zero_lt_one.trans_le r.scales.base
  have v := log_nonneg ((RunQuarter.width_one r.scales.base).trans r.scales.lo)
  have x : 0 < (depth N a:ℝ) := by exact_mod_cast (depth_est r).1
  rw [←mul_assoc (fee ..)] at bound
  have g := le_of_mul_le_mul_right bound (pow_pos x 2)
  rw [level,←div_eq_mul_one_div,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity),r.power] at g
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((N^a)^(1-d))^4)
  apply g.trans
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right price (by positivity : 0 ≤ N^(2*a-42/1000))).trans
  rw [←Real.rpow_mul p.le,←Real.rpow_mul_natCast p.le,←Real.rpow_add p,←Real.rpow_add p]
  exact le_of_eq (by congr 1;push_cast;ring)

theorem short (h : 0 < H) :
    ∀ᶠ N : ℝ in atTop, ∀ {T i : ℕ} {a d u : ℝ} {S : Finset ℂ},
    Regime N T i a →
    (∀ z ∈ S, |z.re| ≤ 1 ∧ 1-d ≤ z.re ∧ u ≤ z.im ∧ z.im ≤ u+span N) →
    (∀ v : ℝ, ((S.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ H*(1+log T)) →
    (∀ z ∈ S, peak T i z) →
    (S.card:ℝ) ≤ N^(4*a*d-41/1000) ∨ obstruction N a u T i := by
  filter_upwards [price h] with N b T i a d u S r box unit large
  have v := log_nonneg ((RunQuarter.width_one r.scales.base).trans r.scales.lo)
  obtain ⟨x,_,g⟩ := short_x r
  obtain ⟨l,e,t⟩ := grid_fits r
  obtain ⟨j,k,p,q,m,w⟩ := reduction x (fits r.block g)
    (show 0 ≤ level T by unfold level;positivity) l e t box unit large
  rcases lt_or_ge (N^(2*a-42/1000)*(depth N a:ℝ)^2) (pairSum j k (depth N a) u (drift N)) with y|y
  · exact Or.inr ⟨j,k,p,q,m,y⟩
  have a₀ : 0 ≤ fee N a H T i := by
    unfold fee cost
    exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (tax_nn ..))
  exact Or.inl (compare r (b r) (w.trans (mul_le_mul_of_nonneg_left y a₀)))

#print axioms time_grid
#print axioms grid_fits
#print axioms sizes
#print axioms tax_bound
#print axioms price
#print axioms compare
#print axioms short
end LocalLegendre.RunFifth.Grid
