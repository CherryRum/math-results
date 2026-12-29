import Conjectures.Goldbach.LocalLegendreRunFifthArc
import Conjectures.Goldbach.LocalLegendreRunArcPairsGram

/-! Use a physical Gaussian width N^0.800 and an integer cell size at most N^0.80025. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify hiding edge
namespace LocalLegendre.RunFifth.Pairs
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

variable {P a b c d g k n M : ℕ} {S : Finset ℕ} {T W C B V K L σ u v : ℝ}
variable {D R H : ℕ} {Y : ℕ → Finset ℂ} {Z : Finset ℂ} {A : ℕ → ℂ}
variable {N X : ℝ}
open LocalLegendre.RunTandem (edge)
open RunFlex.Pairs (slack room wider)

def width (N : ℝ) := N^(800/1000:ℝ)
def height (N : ℝ) := N^(1+1/100000:ℝ)
def step (N : ℝ) := ⌊width N⌋₊+1
def count (N : ℝ) := ⌊height N/step N⌋₊+1
def index (N : ℝ) (z : ℂ) := ⌊|z.im|/step N⌋₊
def cell (N : ℝ) (Z : Finset ℂ) (j : ℕ) := Z.filter fun z => index N z=j

theorem step_pos (N : ℝ) : 0 < (step N:ℝ) := by unfold step; positivity

theorem step_ge (N : ℝ) : width N < step N := by
  simpa [step] using Nat.lt_floor_add_one (width N)

theorem in_cell (N : ℝ) (z : ℂ) :
    edge (step N) (index N z) ≤ |z.im| ∧ |z.im| < edge (step N) (index N z+1) := by
  have p := step_pos N
  unfold edge index
  rw [Nat.cast_add,Nat.cast_one,←le_div_iff₀ p,←div_lt_iff₀ p]
  exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem inside (N : ℝ) {z : ℂ} (i : |z.im| ≤ height N) : index N z ∈ range (count N) :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right i (step_pos N).le)))

theorem room_step (s : RunTandem.Room N) :
    (step N:ℝ) ≤ N^(80025/100000:ℝ) ∧ edge (step N) (count N) ≤ N^(10002/10000:ℝ) := by
  have np := zero_lt_one.trans_le s.base
  have p := step_pos N
  have r := Real.one_le_rpow s.base (by norm_num : (0:ℝ) ≤ 800/1000)
  have h := s.big
  have l : (step N:ℝ) ≤ N^(80025/100000:ℝ) := by
    have a := Nat.floor_le (by positivity : 0 ≤ N^(800/1000:ℝ))
    unfold step width
    push_cast
    have x : 2 ≤ N^((80025/100000:ℝ)-800/1000) := (by linarith only [h] : 2 ≤ RunTandem.slack N).trans
      (Real.rpow_le_rpow_of_exponent_le s.base (by norm_num : (1/10000:ℝ) ≤ 80025/100000-800/1000))
    have y := mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ N^(800/1000:ℝ))
    rw [←Real.rpow_add np,sub_add_cancel] at y
    linarith only [r,a,y]
  refine ⟨l,?_⟩
  have a := (le_div_iff₀ p).mp (Nat.floor_le
    (by unfold height;positivity : 0 ≤ height N/(step N:ℝ)))
  have b : (step N:ℝ) ≤ height N := l.trans (Real.rpow_le_rpow_of_exponent_le s.base
    (by norm_num : (80025/100000:ℝ) ≤ 1+1/100000))
  have x : 2 ≤ N^((10002/10000:ℝ)-(1+1/100000)) := (by linarith only [h] : 2 ≤ RunTandem.slack N).trans
    (Real.rpow_le_rpow_of_exponent_le s.base (by norm_num : (1/10000:ℝ) ≤ 10002/10000-(1+1/100000)))
  have y := mul_le_mul_of_nonneg_right x (by unfold height;positivity : 0 ≤ height N)
  unfold height at y
  rw [←Real.rpow_add np,sub_add_cancel] at y
  unfold edge count
  push_cast
  unfold height at a b ⊢
  linarith only [a,b,y]

def weight (N : ℝ) (Z : Finset ℂ) (f : ℂ → ℝ) (j : ℕ) := ∑ z ∈ cell N Z j, f z

def squareMass (N : ℝ) (Z : Finset ℂ) (f : ℂ → ℝ) :=
  ∑ j ∈ range (count N), (weight N Z f j)^2

theorem weight_nn {f : ℂ → ℝ} (p : ∀ z ∈ Z, 0 ≤ f z) (N : ℝ) (j : ℕ) :
    0 ≤ weight N Z f j := sum_nonneg fun _ i => p _ (mem_filter.mp i).1

theorem gram_le {f : ℂ → ℝ} (n : 1 ≤ N) (p : ∀ z ∈ Z, 0 ≤ f z)
    (h : ∀ z ∈ Z, |z.im| ≤ height N) :
    (∑ z ∈ Z, ∑ y ∈ Z, f z * f y * Locality.kernel (width N) z y) ≤
      16*squareMass N Z f := by
  let R := N^(800/690:ℝ)
  have np := zero_lt_one.trans_le n
  have r : 0 < R := by unfold R;positivity
  have w : RunWidePairs.width R = width N := by
    unfold R RunWidePairs.width width
    rw [←Real.rpow_mul np.le]
    norm_num
  have u : height N ≤ RunWidePairs.height R := by
    unfold R RunWidePairs.height height
    rw [←Real.rpow_mul np.le]
    exact Real.rpow_le_rpow_of_exponent_le n (by norm_num)
  have s : RunWidePairs.step R = step N := by rw [RunWidePairs.step,step,w]
  have idx (x : ℂ) : RunWidePairs.index R x = index N x := by
    rw [RunWidePairs.index,index,s]
  have b := RunWidePairs.gram_le r p (fun x i => (h x i).trans u)
  rw [RunWidePairs.gram,w] at b
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold RunWidePairs.squareMass squareMass
  have c : count N ≤ RunWidePairs.count R := by
    rw [count,RunWidePairs.count,s]
    exact Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right u (step_pos N).le))
  have a : ∀ j, RunWidePairs.weight R Z f j = weight N Z f j := by
    intro j
    simp only [RunWidePairs.weight,weight,RunWidePairs.cell,cell,idx]
  simp_rw [a]
  apply le_of_eq
  symm
  apply sum_subset (range_mono c)
  intro j _ hj
  have e : cell N Z j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z i
    obtain ⟨q,x⟩ := mem_filter.mp i
    exact hj (x ▸ inside N (h z q))
  simp [weight,e]

open RunTandem (Boxes loadSq)
theorem actual_boxes (t : 0 ≤ K)
    (x : ∀ z ∈ Z, z.re ∈ Set.Icc σ (σ+1)) (p : ∀ z ∈ Z, 0 ≤ z.im)
    (q : ∀ v : ℝ, ((Z.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ K) :
    Boxes (cell N Z) (count N) (step N) σ K := by
  refine ⟨t,fun _ _ _ i => x _ (mem_filter.mp i).1,?_,?_⟩
  · intro j _ z i
    obtain ⟨a,b⟩ := mem_filter.mp i
    have e := in_cell N z
    rwa [abs_of_nonneg (p _ a),b] at e
  intro j _ v
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (show cell N Z j ⊆ Z from
    filter_subset ..)))).trans (q v)

theorem critical (s : Size N ((2*M)^k)) (r : σ ∈ Set.Icc (1/2:ℝ) (751/1000))
    (m : 1 ≤ M) (l : k ≤ 4) (a : ∀ n, ‖A n‖ ≤ n.divisors.card)
    (b : ∀ n, n < M → A n = 0) (x : ∀ z ∈ Z, z.re ∈ Set.Icc σ (σ+1))
    (p : ∀ z ∈ Z, 0 ≤ z.im)
    (q : ∀ v : ℝ, ((Z.filter fun z => v ≤ z.im ∧ z.im ≤ v+1).card:ℝ) ≤ slack N)
    (big : ∀ z ∈ Z, 1/slack N ≤ ‖dirichletPoly A (2*M) z‖) :
    loadSq (cell N Z) (count N) ≤ N^(3992/1000*(1-σ)) := by
  have d := room_step (wider s.toSize.toRoom)
  have w := actual_boxes (N:=N) (by linarith only [s.big] : 0 ≤ slack N) x p q
  exact detector s w r le_rfl (Nat.succ_pos _) d.1 d.2 m l a b
    (fun _ _ z i => big z (mem_filter.mp i).1)

open private unit_interval_zero_count from AnalyticNumberTheory.PrimeDistribution.HuxleyDensity

def selected (N : ℝ) (M : ℕ) :=
  ∃ k : ℕ, k ≤ 4 ∧ N^(8042/10000:ℝ) ≤ (((2*M)^k:ℕ):ℝ) ∧
    (((2*M)^k:ℕ):ℝ) ≤ N^(1983/2000:ℝ)

theorem losses (c : 0 < C) : ∀ᶠ N : ℝ in atTop, ∀ {t : ℝ},1 ≤ t → t ≤ height N →
    C*(1+log t) ≤ slack N := by
  filter_upwards [Locality.pay 1 c,eventually_ge_atTop (1:ℝ)] with N e i t j k
  have q := e j k
  rw [pow_one] at q
  exact q.trans (Real.rpow_le_rpow_of_exponent_le i (by unfold Locality.e;norm_num))

theorem zeros :
    ∀ᶠ N : ℝ in atTop, ∀ {T M : ℕ} {σ : ℝ} {Z : Finset ℂ} {A : ℕ → ℂ},
      1 ≤ T → (T:ℝ) ≤ height N → 1 ≤ M → selected N M →
      σ ∈ Set.Icc (1/2:ℝ) (751/1000) →
      (∀ n, ‖A n‖ ≤ n.divisors.card) → (∀ n, n < M → A n = 0) →
      (∀ z ∈ Z,riemannZeta z=0 ∧ σ ≤ z.re ∧ z.re < 1 ∧ (T:ℝ) ≤ z.im ∧
        z.im ≤ 2*T ∧ z.im ≤ height N) →
      (∀ z ∈ Z,1/(64*(1+log T)) ≤ ‖dirichletPoly A (2*M) z‖) →
      loadSq (cell N Z) (count N) ≤ N^(3992/1000*(1-σ)) := by
  obtain ⟨K,p,q⟩ := unit_interval_zero_count
  filter_upwards [room,losses p,losses (by norm_num : (0:ℝ)<64)]
    with N s g h T M σ Z A t v m d r a b z hit
  obtain ⟨k,l,i,j⟩ := d
  have size : Size N ((2*M)^k) := ⟨⟨s,(Real.rpow_le_rpow_of_exponent_le s.base (by norm_num : (7982/10000:ℝ) ≤ 8042/10000)).trans i,j⟩,i⟩
  have u : 1 ≤ (T:ℝ) := by exact_mod_cast t
  have l0 := log_nonneg u
  have y := q t r.1 Z (fun x e => by
    obtain ⟨f,aa,bb,cc,dd,_⟩ := z x e
    exact ⟨f,aa,bb,cc,dd⟩)
  have pos (x : ℂ) (e : x ∈ Z) : 0 ≤ x.im ∧ x.im ≤ height N :=
    ⟨(Nat.cast_nonneg _).trans (z x e).2.2.2.1,(z x e).2.2.2.2.2⟩
  have re (x : ℂ) (e : x ∈ Z) : x.re ∈ Set.Icc σ (σ+1) :=
    ⟨(z x e).2.1,by linarith [(z x e).2.2.1,r.1]⟩
  have big (x : ℂ) (e : x ∈ Z) : 1/slack N ≤ ‖dirichletPoly A (2*M) x‖ :=
    (one_div_le_one_div_of_le (by positivity) (h u v)).trans (hit x e)
  exact critical size r m l a b re (fun x e => (pos x e).1)
    (fun u' => (y u').trans (g u v)) big

#print axioms step_pos
#print axioms step_ge
#print axioms in_cell
#print axioms inside
#print axioms room_step
#print axioms weight_nn
#print axioms gram_le
#print axioms actual_boxes
#print axioms critical
#print axioms losses
#print axioms zeros
end LocalLegendre.RunFifth.Pairs
