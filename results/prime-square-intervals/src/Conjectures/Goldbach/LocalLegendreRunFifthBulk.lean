import Conjectures.Goldbach.LocalLegendreLocalityBasics
import Conjectures.Goldbach.LocalLegendreLocalityIngham
import Conjectures.Goldbach.LocalLegendreRunFifthTail
import Conjectures.Goldbach.LocalLegendreRunFifthCells
import Conjectures.Goldbach.LocalLegendreRunFifthRouting

/-! A finite covering lemma for weighted cell energy. A point can have many valid witnesses. -/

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
open LocalLegendre.Spectral (swallow)
open LocalLegendre.SplitLine (mass)
open LocalLegendre.Locality (pos_e small_e pay price census_at)
open LocalLegendre.RunFifth.Pairs (cell count index step weight squareMass height)
variable {N T d : ℝ} {S Z : Finset ℂ}

def mult (z : ℂ) : ℝ := zeroMultiplicity z
def bill (N : ℝ) (S : Finset ℂ) := squareMass N S mult

theorem mult_nn (z : ℂ) : 0 ≤ mult z := Nat.cast_nonneg _

theorem energy_cover {ι : Type*} {J : Finset ι} {F : ι → Finset ℂ} {f : ℂ → ℝ} {B : ℝ}
    (p : ∀ z ∈ S,0 ≤ f z)
    (a : ∀ i ∈ J,F i ⊆ S) (b : ∀ z ∈ S, ∃ i ∈ J,z ∈ F i)
    (u : ∀ i ∈ J,squareMass N (F i) f ≤ B) :
    squareMass N S f ≤ (J.card:ℝ)^2*B := by
  have row (k : ℕ) (_ : k ∈ range (count N)) : weight N S f k ^ 2 ≤
      J.card * ∑ i ∈ J,weight N (F i) f k ^ 2 := by
    apply le_trans _ (sq_sum_le_card_mul_sum_sq (f:=fun i => weight N (F i) f k))
    apply pow_le_pow_left₀ (RunFifth.Pairs.weight_nn p _ _)
    have d (i : ι) (e : i ∈ J) : weight N (F i) f k =
        ∑ z ∈ cell N S k, if z ∈ F i then f z else 0 := by
      rw [←sum_filter,weight]
      apply sum_congr _ (fun _ _ => rfl)
      ext z
      simp only [cell,mem_filter]
      exact ⟨fun x => ⟨⟨a i e x.1,x.2⟩,x.1⟩,fun x => ⟨x.2,x.1.2⟩⟩
    rw [sum_congr rfl d,sum_comm]
    apply sum_le_sum
    intro z e
    have j := (mem_filter.mp e).1
    obtain ⟨i,m,v⟩ := b z j
    have l := single_le_sum (s:=J) (f:=fun i => if z ∈ F i then f z else 0)
      (fun _ _ => by split <;> first | exact p z j | exact le_rfl) m
    simpa only [v,↓reduceIte] using l
  apply (sum_le_sum row).trans
  rw [←mul_sum,sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have l := sum_le_sum u
  rw [sum_const,nsmul_eq_mul] at l
  exact l

theorem bill_cover {ι : Type*} {J : Finset ι} {F : ι → Finset ℂ} {B : ℝ}
    (a : ∀ i ∈ J,F i ⊆ S) (b : ∀ z ∈ S, ∃ i ∈ J,z ∈ F i)
    (u : ∀ i ∈ J,bill N (F i) ≤ B) :
    bill N S ≤ (J.card:ℝ)^2*B :=
  energy_cover (fun _ _ => mult_nn _) a b u

theorem split_bill {A B : Finset ℂ} {U : ℝ} (a : A ⊆ S) (b : B ⊆ S)
    (c : ∀ z ∈ S, z ∈ A ∨ z ∈ B) (x : bill N A ≤ U) (y : bill N B ≤ U) :
    bill N S ≤ 4*U := by
  let F := fun t : Bool => if t then A else B
  have sub : ∀ i ∈ (univ : Finset Bool),F i ⊆ S := by
    intro i _
    cases i
    · exact b
    exact a
  have w := bill_cover (N:=N) (B:=U) sub (by
    intro z j
    rcases c z j with h|h
    · exact ⟨true,mem_univ _,h⟩
    exact ⟨false,mem_univ _,h⟩) (by intro i _;cases i;exact y;exact x)
  norm_num at w
  exact w

#print axioms mult_nn
#print axioms energy_cover
#print axioms bill_cover
#print axioms split_bill
end LocalLegendre.RunFifth
end

/-! Two ways to charge a collection of zeros. Either pair a uniform cell bound with global density or use a direct count of pairs. -/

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
open LocalLegendre.Spectral (swallow)
open LocalLegendre.SplitLine (mass)
open LocalLegendre.Locality (pos_e small_e pay price census_at)
open LocalLegendre.RunFifth.Pairs (cell count index step weight squareMass height)
variable {N T d : ℝ} {S Z : Finset ℂ}

def zone (N d : ℝ) (S : Finset ℂ) : Prop :=
  S ⊆ Spectral.box N Locality.e ∧ ∀ z ∈ S, 1-z.re ≤ d

theorem window_sum (q : zone N d S) :
    ∑ j ∈ range (count N),weight N S mult j = mass S := by
  have f (z : ℂ) (i : z ∈ S) : index N z ∈ range (count N) :=
    RunFifth.Pairs.inside N (mem_nontrivialZerosUpTo.mp (q.1 i)).2.2.2
  exact sum_fiberwise_of_maps_to f mult

theorem max_bill (q : zone N d S) {B : ℝ} (l : ∀ j : ℕ, mass (cell N S j) ≤ B) :
    bill N S ≤ B*mass S := by
  rw [←window_sum q,mul_sum]
  unfold bill squareMass
  apply sum_le_sum
  intro j _
  rw [sq]
  exact mul_le_mul_of_nonneg_right (l j) (RunFifth.Pairs.weight_nn (fun _ _ => mult_nn _) _ _)

theorem all_mass :
    ∀ᶠ N : ℝ in atTop, ∀ {d : ℝ} {S : Finset ℂ}, d ∈ Set.Icc (0:ℝ) 1 →
      zone N d S → mass S ≤ N^(12/5*d+4*Locality.e) := by
  filter_upwards [census_at,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by linarith [pos_e] : 0 < 1+Locality.e)).eventually_ge_atTop 2]
    with N c n l d S h q
  apply (c l le_rfl h.1 q.1 q.2).trans
  apply Real.rpow_le_rpow_of_exponent_le n
  unfold Locality.e
  linarith only [h.2]

theorem with_multiplicity :
    ∀ᶠ N : ℝ in atTop,∀ S ⊆ Spectral.box N Locality.e,
      bill N S ≤ (N^Locality.e)^2*RunTandem.loadSq (cell N S) (count N) := by
  filter_upwards [price] with N h S i
  have each (z : ℂ) (j : z ∈ S) : mult z ≤ N^Locality.e := by
    obtain ⟨a,b,c,f⟩ := mem_nontrivialZerosUpTo.mp (i j)
    have one : ({z}:Finset ℂ) ⊆ nontrivialZerosUpTo |z.im| :=
      singleton_subset_iff.mpr (mem_nontrivialZerosUpTo.mpr ⟨a,b,c,le_rfl⟩)
    simpa [mult,mass] using h (abs_nonneg z.im) le_rfl f one (by simp)
  rw [RunTandem.loadSq,mul_sum]
  unfold bill squareMass
  apply sum_le_sum
  intro j _
  rw [←mul_pow,mul_comm (N^Locality.e)]
  apply pow_le_pow_left₀ (RunFifth.Pairs.weight_nn (fun _ _ => mult_nn _) _ _)
  have a := sum_le_sum (s:=cell N S j) (fun z k => each z (mem_filter.mp k).1)
  rw [sum_const,nsmul_eq_mul] at a
  exact a

#print axioms window_sum
#print axioms max_bill
#print axioms all_mass
#print axioms with_multiplicity
end LocalLegendre.RunFifth
end

/-! The full rational Ingham exponent gives enough room for the widest cells. -/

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
open LocalLegendre.Spectral (swallow)
open LocalLegendre.SplitLine (mass)
open LocalLegendre.Locality (pos_e small_e pay price census_at)
open LocalLegendre.RunFifth.Pairs (cell count index step weight squareMass height)
variable {N T d : ℝ} {S Z : Finset ℂ}

open LocalLegendre.Spectral (census)

theorem deep_mass :
    ∀ᶠ N : ℝ in atTop, ∀ {d : ℝ} {S : Finset ℂ}, 425/1000 ≤ d →
      zone N d S → mass S ≤ N^(2106/1000*d+2*Locality.e) := by
  obtain ⟨C,hC,H⟩ := Locality.symmetric_ingham
  obtain ⟨B,hB,F⟩ := sum_zeroMultiplicity_nontrivialZerosUpTo_le
  filter_upwards [pay 8 hC,pay 1 hB,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (show 0 < 1+Locality.e by linarith [pos_e])).eventually_ge_atTop 2]
    with N c b n t d S hd q
  have np : 0 < N := by linarith
  let T := N^(1+Locality.e)
  have a : 2 ≤ T := t
  have tr : 1 ≤ T := by linarith
  rcases le_total d (1/2) with h|h
  · have u : mass S ≤ census (nontrivialZerosUpTo T) d :=
      sum_le_sum_of_subset_of_nonneg (fun z i => mem_filter.mpr ⟨q.1 i,q.2 z i⟩)
        (fun _ _ _ => Nat.cast_nonneg _)
    apply (u.trans (H a (by linarith) h)).trans
    apply (mul_le_mul_of_nonneg_right (c tr le_rfl) (by positivity : 0 ≤ T^(3*d/(1+d)))).trans
    unfold T
    rw [←Real.rpow_mul np.le,←Real.rpow_add np]
    apply Real.rpow_le_rpow_of_exponent_le n.le
    rw [←mul_div_assoc]
    apply add_le_of_le_sub_left
    rw [div_le_iff₀ (by linarith : 0 < 1+d)]
    unfold Locality.e
    nlinarith [mul_nonneg (by linarith : 0 ≤ d) (sub_nonneg.mpr hd)]
  have u : mass S ≤ mass (nontrivialZerosUpTo T) :=
    sum_le_sum_of_subset_of_nonneg q.1 (fun _ _ _ => Nat.cast_nonneg _)
  apply (u.trans (F T a)).trans
  rw [mul_right_comm]
  have bc := b tr le_rfl
  rw [pow_one] at bc
  apply (mul_le_mul_of_nonneg_right (show B*log T ≤ N^Locality.e by linarith) (by linarith : 0 ≤ T)).trans
  unfold T
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le n.le (by unfold Locality.e; linarith)

#print axioms deep_mass
end LocalLegendre.RunFifth
end

/-! Cell estimates for undetected blocks and the deep part of the strip. -/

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
open LocalLegendre.Spectral (swallow)
open LocalLegendre.SplitLine (mass)
open LocalLegendre.Locality (pos_e small_e pay price census_at)
open LocalLegendre.RunFifth.Pairs (cell count index step weight squareMass height)
variable {N T d : ℝ} {S Z : Finset ℂ}

open RunQuarter (difficult)
open RunFifth.Integral (high)

def positive (S : Finset ℂ) : Prop := ∀ z ∈ S,0 ≤ z.im

theorem cell_window (s : RunTandem.Room N) (p : positive S) (j : ℕ) :
    ∀ z ∈ cell N S j, RunTandem.edge (step N) j ≤ z.im ∧
      z.im ≤ RunTandem.edge (step N) j + width N := by
  intro z i
  obtain ⟨a,b⟩ := mem_filter.mp i
  have e := RunFifth.Pairs.in_cell N z
  rw [abs_of_nonneg (p z a),b,RunTandem.edge_step] at e
  exact ⟨e.1,e.2.le.trans (add_le_add (le_refl _) (RunFifth.Pairs.room_step s).1)⟩

theorem quiet_bill :
    ∀ᶠ N : ℝ in atTop, ∀ {T : ℕ} {d : ℝ} {S : Finset ℂ}, Scales N T →
      d ∈ Set.Icc (0:ℝ) (425/1000) → zone N d S →
      (∀ z ∈ S, (T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) → (∀ z ∈ S, ¬difficult T z) →
      bill N S ≤ N^(39976/10000*d+6*Locality.e) := by
  filter_upwards [high] with N h T d S t r q e b
  have np := zero_lt_one.trans_le t.base
  have a := h (weaken t) r.1 (by linarith only [r.2]) q.1 q.2 e b
  have g (j : ℕ) : mass (cell N S j) ≤ mass S :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.cast_nonneg _)
  apply ((max_bill q g).trans (mul_self_le_mul_self (by unfold mass;positivity) a)).trans
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le t.base (by linarith only [r.1,pos_e])

theorem deep_bill :
    ∀ᶠ N : ℝ in atTop, ∀ {d : ℝ} {S : Finset ℂ}, d ∈ Set.Icc (425/1000:ℝ) 1 →
      zone N d S → positive S → bill N S ≤ N^(39976/10000*d+6*Locality.e) := by
  filter_upwards [RunTandem.room,price,deep_mass,(tendsto_rpow_atTop pos_e).eventually_ge_atTop 2]
    with N s c f b d S r q p
  have np := zero_lt_one.trans_le s.base
  suffices g : ∀ j, mass (cell N S j) ≤ N^(2*Locality.e+80025/100000) by
    apply ((max_bill q g).trans (mul_le_mul_of_nonneg_left (f r.1 q) (by positivity))).trans
    rw [← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le s.base (by linarith only [r.1,pos_e])
  intro j
  rcases (cell N S j).eq_empty_or_nonempty with e|e
  · rw [e,mass,sum_empty];positivity
  let L := RunTandem.edge (step N) j
  let H := min (height N) (L+width N)
  have hl : 0 ≤ L := by unfold L RunTandem.edge; positivity
  have lim (z : ℂ) (i : z ∈ cell N S j) : L ≤ |z.im| ∧ |z.im| ≤ H := by
    obtain ⟨a,b'⟩ := cell_window s p j z i
    have l := (mem_nontrivialZerosUpTo.mp (q.1 (mem_filter.mp i).1)).2.2.2
    rw [abs_of_nonneg (p _ (mem_filter.mp i).1)] at l ⊢
    exact ⟨a,le_min l b'⟩
  have sub : cell N S j ⊆ nontrivialZerosUpTo H := by
    intro z i
    obtain ⟨a,b',u,_⟩ := mem_nontrivialZerosUpTo.mp (q.1 (mem_filter.mp i).1)
    exact mem_nontrivialZerosUpTo.mpr ⟨a,b',u,(lim z i).2⟩
  obtain ⟨z,i⟩ := e
  apply (c hl ((lim z i).1.trans (lim z i).2) (min_le_left _ _) sub
    (fun x j => (lim x j).1)).trans
  have w := width_one s.base
  have eq : 2*width N*N^Locality.e ≤ N^(2*Locality.e+80025/100000) := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b
      (zero_le_one.trans w)) (by positivity : 0 ≤ N^Locality.e)).trans
    unfold width
    rw [←Real.rpow_add np,←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le s.base (by linarith)
  exact (mul_le_mul_of_nonneg_right (by
    linarith only [w,show H ≤ L+width N from min_le_right ..]) (by positivity)).trans eq

#print axioms cell_window
#print axioms quiet_bill
#print axioms deep_bill
end LocalLegendre.RunFifth
