import Conjectures.Goldbach.LocalLegendreRunFlexEnvelope

/-! Hold the local and global time lengths apart and move the direct pair threshold to d = 0.249. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth.Pairs
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}
variable {N X : ℝ}
open LocalLegendre.RunTandem (budget)

open RunFlex.Pairs (slack envelope divisors powered one_length small_length)
structure Size (N : ℝ) (P : ℕ) : Prop extends RunFlex.Pairs.Size N P where
  lower : N^(8042/10000:ℝ) ≤ P

theorem ledger (s : Size N P) (d : D ≤ 16) (u : W ≤ N^(80025/100000:ℝ)) :
    budget P D (2*W) (2*N^(10002/10000:ℝ)) (slack N) ≤
      (slack N)^3*((P:ℝ)^2*N^(180045/100000:ℝ)+(P:ℝ)^4) := by
  have x := s.big
  have xp : 1 ≤ slack N := by linarith only [x]
  have np := zero_lt_one.trans_le s.base
  have lp := log_nonneg (one_length s.toSize)
  have pp := zero_lt_one.trans_le (one_length s.toSize)
  have l := log_le_log pp (small_length s.toSize)
  have q : 1+log P ≤ slack N := by linarith only [s.log,l,lp]
  have r : 1+log ((P:ℝ)*P) ≤ slack N := by
    rw [Real.log_mul pp.ne' pp.ne']
    linarith only [s.log,l]
  have w' := u.trans ((Real.rpow_le_rpow_of_exponent_le s.base
    (by norm_num : (80025/100000:ℝ) ≤ 8042/10000)).trans s.lower)
  have e : 2*W+4*P*(1+log P) ≤ 6*(P:ℝ)*slack N := by
    linarith only [w',mul_le_mul_of_nonneg_left q pp.le,le_mul_of_one_le_right pp.le xp]
  have d' : (D:ℝ)+1 ≤ 17 := by exact_mod_cast (show D+1≤17 by omega)
  have f : 4*(P:ℝ)^2*(D+1:ℝ)*(1+log ((P:ℝ)*P)) ≤ 4*(P:ℝ)^2*17*slack N := by
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_length s.toSize) (one_length s.toSize))
    gcongr
  unfold budget
  rw [mul_add ((slack N)^3)]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ (P:ℝ)^2*slack N))
      (by positivity : 0 ≤ 2*N^(10002/10000:ℝ))).trans
    rw [show (180045/100000:ℝ)=80025/100000+10002/10000 by norm_num,Real.rpow_add np]
    have z : 4*slack N ≤ (slack N)^3 := by
      nlinarith only [x,mul_nonneg (show 0≤ slack N by linarith) (sub_nonneg.mpr
        (show 4≤(slack N)^2 by nlinarith only [x]))]
    convert mul_le_mul_of_nonneg_right z (by positivity : 0 ≤
      (P:ℝ)^2*(N^(80025/100000:ℝ)*N^(10002/10000:ℝ))) using 1
    ring
  have := log_nonneg (one_le_mul_of_one_le_of_one_le (one_length s.toSize) (one_length s.toSize))
  apply (mul_le_mul (mul_le_mul_of_nonneg_left e pp.le) f (by positivity) (by positivity)).trans
  have z := mul_le_mul_of_nonneg_right s.big
    (by positivity : 0 ≤ (slack N)^2*(P:ℝ)^4)
  convert z using 1 <;> ring

theorem terms (s : Size N P) (r : σ ∈ Set.Icc (1/2:ℝ) (751/1000)) :
    (slack N)^68*(P:ℝ)^(-4*σ)*((P:ℝ)^2*N^(180045/100000:ℝ)) ≤ N^(3992/1000*(1-σ)) ∧
    (slack N)^68*(P:ℝ)^(-4*σ)*(P:ℝ)^4 ≤ N^(3992/1000*(1-σ)) := by
  have np := zero_lt_one.trans_le s.base
  have pp := zero_lt_one.trans_le (one_length s.toSize)
  have b : (slack N)^68 = N^(68/80000:ℝ) := by
    unfold slack
    rw [←Real.rpow_mul_natCast np.le]
    norm_num
  rw [b]
  constructor
  · rw [←mul_assoc,mul_assoc (N^(68/80000:ℝ)),←Real.rpow_add_natCast pp.ne']
    push_cast
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) s.lower
        (by linarith [r.1] : -4*σ+2 ≤ 0))
      (by positivity : 0 ≤ N^(68/80000:ℝ)))
      (by positivity : 0 ≤ N^(180045/100000:ℝ))).trans
    rw [←Real.rpow_mul np.le,←Real.rpow_add np,←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le s.base (by linarith only [r.2])
  rw [mul_assoc,←Real.rpow_add_natCast pp.ne']
  push_cast
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pp.le s.hi
    (by linarith [r.2] : 0 ≤ -4*σ+4)) (by positivity : 0 ≤ N^(68/80000:ℝ))).trans
  rw [←Real.rpow_mul np.le,←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le s.base (by linarith only [r.2])

theorem pay_both (s : Size N P) (r : σ ∈ Set.Icc (1/2:ℝ) (751/1000)) :
    (slack N)^67*(P:ℝ)^(-4*σ)*((P:ℝ)^2*N^(180045/100000:ℝ)+(P:ℝ)^4) ≤
      N^(3992/1000*(1-σ)) := by
  have x := s.big
  have y : 0 < slack N := by linarith
  obtain ⟨a,b⟩ := terms s r
  have z := add_le_add a b
  rw [←mul_add,←two_mul] at z
  apply le_of_mul_le_mul_left _ y
  have t : 0 ≤ N^(3992/1000*(1-σ)) := Real.rpow_nonneg (zero_le_one.trans s.base) _
  apply le_trans _ (mul_le_mul_of_nonneg_right (by linarith only [x] : (2:ℝ) ≤ slack N) t)
  convert z using 1
  ring

theorem saving (s : Size N P) (r : σ ∈ Set.Icc (1/2:ℝ) (751/1000))
    (k : 0 ≤ K) (j : K ≤ slack N) (u : W ≤ N^(80025/100000:ℝ)) :
    (9*K)^2*((slack N^9*(P:ℝ)^(-σ)*(1+log P)^2)^4 *
      budget P 16 (2*W) (2*N^(10002/10000:ℝ)) (slack N)) * (slack N^4)^4 ≤
        N^(3992/1000*(1-σ)) := by
  have x := s.big
  have xp : 0 < slack N := by linarith only [x]
  have np := zero_lt_one.trans_le s.base
  have pp := zero_lt_one.trans_le (one_length s.toSize)
  have lp := Real.log_nonneg (one_length s.toSize)
  have l := Real.log_le_log pp (small_length s.toSize)
  have q : 1+log P ≤ slack N := by linarith only [s.log,l,lp]
  have d := ledger s (by decide : 16 ≤ 16) u
  have a : 9*K ≤ slack N*slack N := mul_le_mul (by linarith only [x]) j k xp.le
  have b : slack N^9*(P:ℝ)^(-σ)*(1+log P)^2 ≤
      slack N^9*(P:ℝ)^(-σ)*slack N^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q 2) (by positivity)
  apply le_trans _ (pay_both s r)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (slack N^9*(P:ℝ)^(-σ)*(1+log P)^2)^4))
    (sq_nonneg (9*K))) (by positivity : 0 ≤ (slack N^4)^4)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) a 2)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 4) (by positivity :
      0 ≤ slack N^3*((P:ℝ)^2*N^(180045/100000:ℝ)+(P:ℝ)^4))) (by positivity) (by positivity))
    (by positivity : 0 ≤ (slack N^4)^4)).trans_eq
  rw [show (P:ℝ)^(-4*σ)=((P:ℝ)^(-σ))^4 by
    rw [←Real.rpow_mul_natCast pp.le];congr 1;push_cast;ring]
  ring

open RunTandem (Boxes loadSq observed edge)
theorem detector (s : Size N ((2*M)^k)) (y : Boxes Y R H σ K)
    (r : σ ∈ Set.Icc (1/2:ℝ) (751/1000)) (j : K ≤ slack N)
    (w : 0 < H) (u : (H:ℝ) ≤ N^(80025/100000:ℝ)) (t : edge H R ≤ N^(10002/10000:ℝ))
    (m : 1 ≤ M) (l : k ≤ 4) (a : ∀ n, ‖A n‖ ≤ n.divisors.card)
    (b : ∀ n, n < M → A n = 0)
    (big : ∀ j ∈ range R, ∀ x ∈ Y j, 1/slack N ≤ ‖dirichletPoly A (2*M) x‖) :
    loadSq Y R ≤ N^(3992/1000*(1-σ)) := by
  have x := s.big
  have xp : 0 < slack N := by linarith only [x]
  have np := zero_lt_one.trans_le s.base
  obtain ⟨f,eq,bound,supp⟩ := polynomial_power A a b k
  have hit (j : ℕ) (i : j ∈ range R) (z : ℂ) (q : z ∈ Y j) :
      1/slack N^4 ≤ ‖dirichletPoly f ((2*M)^k) z‖ := by
    rw [eq,norm_pow]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (big j i z q) k)
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith only [x]) l)
  have h := powered m l
  have g := observed y h
    (fun n i e => supp n (lt_of_not_ge fun v => e (mem_Icc.mpr ⟨v,(mem_Icc.mp i).2⟩)))
    (fun n i => envelope (A:=f) s.toSize r (h.sub i) (h.low _ i) l (bound _ (h.sub i)))
    (by positivity) (by positivity : 0 < N^(10002/10000:ℝ)) w t xp.le
    (fun _ p q => divisors s.toSize p q) (by positivity) hit
  rw [div_pow,one_pow,←div_eq_mul_one_div,div_le_iff₀ (by positivity)] at g
  exact g.trans (saving s r y.nn j u)

#print axioms ledger
#print axioms terms
#print axioms pay_both
#print axioms saving
#print axioms detector
end LocalLegendre.RunFifth.Pairs
