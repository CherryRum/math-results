import Conjectures.Goldbach.LocalLegendreRunFifthSelected

/-! Sum all height slabs, handle small heights and reflect to both signs. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

section
open RunQuarter (difficult)
open LocalLegendre.Spectral (swallow)
open LocalLegendre.SplitLine (mass)
open LocalLegendre.Locality (pos_e small_e pay price census_at)
open LocalLegendre.RunFifth.Pairs (cell count index step weight squareMass height)
variable {N T d : ℝ} {S Z : Finset ℂ}

theorem cut {A : Finset ℂ} (q : zone N d S) (a : A ⊆ S) : zone N d A :=
  ⟨Subset.trans a q.1,fun z i => q.2 z (a i)⟩

theorem two (n : 1 ≤ N) (l : 4 ≤ N^Locality.e) {x : ℝ} {C : ℝ} (h : C ≤ 4*N^x) :
    C ≤ N^(x+Locality.e) := by
  rw [Real.rpow_add (zero_lt_one.trans_le n),mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right l (Real.rpow_nonneg (zero_le_one.trans n) _))

theorem slab :
    ∀ᶠ N : ℝ in atTop, Thin N → ∀ {T : ℕ} {d : ℝ} {S : Finset ℂ}, Scales N T →
      d ∈ Set.Icc (16/100:ℝ) (425/1000) → zone N d S →
      (∀ z ∈ S,(T:ℝ) ≤ z.im ∧ z.im ≤ 2*T) →
      bill N S ≤ N^(39976/10000*d+7*Locality.e) := by
  filter_upwards [quiet_bill,hard_bill,(tendsto_rpow_atTop pos_e).eventually_ge_atTop 4]
    with N quiet hard x thin T d S s r q l
  let A := S.filter (difficult T)
  let B := S.filter fun z => ¬difficult T z
  have a : A ⊆ S := filter_subset ..
  have b : B ⊆ S := filter_subset ..
  have c : ∀ z ∈ S,z ∈ A ∨ z ∈ B := by
    intro z i
    by_cases u : difficult T z
    · exact Or.inl (mem_filter.mpr ⟨i,u⟩)
    exact Or.inr (mem_filter.mpr ⟨i,u⟩)
  rw [show 39976/10000*d+7*Locality.e=39976/10000*d+6*Locality.e+Locality.e by ring]
  exact two s.base x (split_bill a b c
    (hard thin s r (cut q a) (fun z i => l z (a i)) (fun _ i => (mem_filter.mp i).2))
    (quiet s ⟨by linarith [r.1],r.2⟩ (cut q b) (fun z i => l z (b i))
      (fun _ i => (mem_filter.mp i).2)))

theorem low :
    ∀ᶠ N : ℝ in atTop, ∀ {d : ℝ} {S : Finset ℂ}, 0 ≤ d → zone N d S →
      (∀ z ∈ S, |z.im| ≤ 2*width N) → bill N S ≤ N^(39976/10000*d+9*Locality.e) := by
  filter_upwards [census_at,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).eventually_ge_atTop 2]
    with N g n x d S p q l
  have np := zero_lt_one.trans_le n
  have w := width_one n
  have a : 2*width N ≤ N^(80125/100000:ℝ) := by
    apply (mul_le_mul_of_nonneg_right x (zero_le_one.trans w)).trans
    unfold width
    rw [←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n (by norm_num)
  have sub : S ⊆ nontrivialZerosUpTo (N^(80125/100000:ℝ)) := by
    intro z i
    obtain ⟨b,c,t,_⟩ := mem_nontrivialZerosUpTo.mp (q.1 i)
    exact mem_nontrivialZerosUpTo.mpr ⟨b,c,t,(l z i).trans a⟩
  have b := g (by linarith only [w,a] : 2 ≤ N^(80125/100000:ℝ)) (by linarith [pos_e]) p sub q.2
  have h (j : ℕ) : mass (cell N S j) ≤ mass S :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.cast_nonneg _)
  apply (max_bill q h).trans
  apply (mul_self_le_mul_self (by unfold mass;positivity) b).trans
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le n (by linarith only [p,pos_e])

#print axioms cut
#print axioms two
#print axioms slab
#print axioms low
end

section
open LocalLegendre.Spectral (swallow)
open LocalLegendre.SplitLine (mass)
open LocalLegendre.Locality (pos_e small_e pay price census_at)
open LocalLegendre.RunFifth.Pairs (cell count index step weight squareMass height)
variable {N T d : ℝ} {S Z : Finset ℂ}

theorem top_bill :
    ∀ᶠ N : ℝ in atTop, Thin N → ∀ {d : ℝ} {S : Finset ℂ}, d ∈ Set.Icc (16/100:ℝ) (425/1000) →
      zone N d S → (∀ z ∈ S,2*width N ≤ z.im) →
      bill N S ≤ N^(39976/10000*d+9*Locality.e) := by
  filter_upwards [slab,RunTandem.room,pay 1 (by norm_num : (0:ℝ)<2)]
    with N g s h thin d S r q l
  have np := zero_lt_one.trans_le s.base
  have w := width_one s.base
  let U := ⌊height N⌋₊
  let J := Ingham.blocks 0 U
  let F := fun i : ℕ => S.filter (fun z => (2:ℝ)^i ≤ z.im ∧ z.im ≤ 2*2^i)
  have a : 1 ≤ height N := Real.one_le_rpow s.base (by norm_num)
  have u : 1 ≤ U := (Nat.one_le_floor_iff _).mpr a
  have uh : (U:ℝ) ≤ height N := Nat.floor_le (zero_le_one.trans a)
  have js : (J.card:ℝ) ≤ N^Locality.e := by
    apply (Ingham.block_count u).trans
    have c := h (show (1:ℝ) ≤ U by exact_mod_cast u) uh
    rw [pow_one] at c
    exact c
  have sub (i : ℕ) (_ : i ∈ J) : F i ⊆ S := filter_subset ..
  have cover (z : ℂ) (j : z ∈ S) : ∃ i ∈ J,z ∈ F i := by
    have y : 1 ≤ z.im := by linarith only [w,l z j]
    have b := (le_abs_self z.im).trans (mem_nontrivialZerosUpTo.mp (q.1 j)).2.2.2
    have t : ⌊z.im⌋₊ ≤ U := Nat.floor_mono b
    have v : ⌊z.im⌋₊ ≠ 0 := by have := (Nat.one_le_floor_iff _).mpr y;omega
    let i := Nat.log 2 ⌊z.im⌋₊
    have k : 2^i ≤ ⌊z.im⌋₊ := Nat.pow_log_le_self _ v
    have p : ⌊z.im⌋₊ < 2*2^i := by
      simpa [i,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self one_lt_two ⌊z.im⌋₊
    have x : (2:ℝ)^i ≤ z.im := by
      apply le_trans _ (Nat.floor_le (by linarith only [y] : 0 ≤ z.im))
      exact_mod_cast k
    have m : z.im ≤ (2:ℝ)*2^i := by
      apply (Nat.lt_floor_add_one _).le.trans
      exact_mod_cast (show ⌊z.im⌋₊+1 ≤ 2*2^i from p)
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right t)),
      by positivity,k.trans t⟩,mem_filter.mpr ⟨j,x,m⟩⟩
  have ctl (i : ℕ) (j : i ∈ J) : bill N (F i) ≤ N^(39976/10000*d+7*Locality.e) := by
    rcases (F i).eq_empty_or_nonempty with e|e
    · rw [e];simp [bill,squareMass,weight,cell];positivity
    obtain ⟨z,b⟩ := e
    obtain ⟨f,_,y⟩ := mem_filter.mp b
    have lo : width N ≤ ((2^i:ℕ):ℝ) := by push_cast;linarith only [y,l z f]
    have hi : ((2^i:ℕ):ℝ) ≤ height N := (Nat.cast_le.mpr (mem_filter.mp j).2.2).trans uh
    have sc : Scales N (2^i:ℕ) := ⟨s.base,(by norm_num : (2:ℝ) ≤ 200).trans s.big,lo,hi⟩
    apply g thin sc r (cut q (sub i j))
    intro x m
    push_cast
    exact (mem_filter.mp m).2
  apply (bill_cover sub cover ctl).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) js 2)
    (by positivity : 0 ≤ N^(39976/10000*d+7*Locality.e))).trans_eq
  rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add np]
  congr 1
  push_cast
  ring

#print axioms top_bill
end

section
open LocalLegendre.Spectral (swallow)
open LocalLegendre.SplitLine (mass)
open LocalLegendre.Locality (pos_e small_e pay price census_at)
open LocalLegendre.RunFifth.Pairs (cell count index step weight squareMass height)
variable {N T d : ℝ} {S Z : Finset ℂ}

theorem positive_bill :
    ∀ᶠ N : ℝ in atTop, Thin N → ∀ {d : ℝ} {S : Finset ℂ}, d ∈ Set.Icc (16/100:ℝ) 1 →
      zone N d S → positive S → bill N S ≤ N^(39976/10000*d+10*Locality.e) := by
  filter_upwards [low,top_bill,deep_bill,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop pos_e).eventually_ge_atTop 4] with N g f h n a thin d S e q p
  by_cases t : d ≤ 425/1000
  · let A := S.filter (fun z => z.im ≤ 2*width N)
    let B := S.filter (fun z => 2*width N ≤ z.im)
    have u : A ⊆ S := filter_subset ..
    have v : B ⊆ S := filter_subset ..
    have c (z : ℂ) (i : z ∈ S) : z ∈ A ∨ z ∈ B := by
      rcases le_total z.im (2*width N) with l|l
      · exact Or.inl (mem_filter.mpr ⟨i,l⟩)
      exact Or.inr (mem_filter.mpr ⟨i,l⟩)
    rw [show 39976/10000*d+10*Locality.e=39976/10000*d+9*Locality.e+Locality.e by ring]
    exact two n a (split_bill u v c
      (g (by linarith [e.1]) (cut q u) (fun z i => by
        rw [abs_of_nonneg (p z (u i))]; exact (mem_filter.mp i).2))
      (f thin ⟨e.1,t⟩ (cut q v) (fun _ i => (mem_filter.mp i).2)))
  exact (h ⟨(lt_of_not_ge t).le,e.2⟩ q p).trans (Real.rpow_le_rpow_of_exponent_le n
    (by linarith only [pos_e]))

theorem reflect (q : zone N d S) :
    zone N d (S.image star) ∧ bill N (S.image star) = bill N S := by
  have idx (z : ℂ) : index N (star z) = index N z := by
    change ⌊|-z.im| / step N⌋₊ = _
    rw [abs_neg]
    rfl
  constructor
  · constructor
    · intro y i
      obtain ⟨z,j,rfl⟩ := mem_image.mp i
      obtain ⟨a,b,c,f⟩ := mem_nontrivialZerosUpTo.mp (q.1 j)
      change conj z ∈ nontrivialZerosUpTo _
      exact mem_nontrivialZerosUpTo.mpr ⟨by rw [riemannZeta_conj,a,map_zero],
        by simpa using b,by simpa using c,by simpa using f⟩
    intro y i
    obtain ⟨z,j,rfl⟩ := mem_image.mp i
    exact q.2 z j
  unfold bill squareMass
  apply sum_congr rfl
  intro j _
  have eq : cell N (S.image star) j = (cell N S j).image star := by
    simp only [cell,filter_image,idx]
  unfold weight
  rw [eq,sum_image (fun _ _ _ _ h => star_injective h)]
  congr 1
  apply sum_congr rfl
  intro z i
  obtain ⟨_,a,b,_⟩ := mem_nontrivialZerosUpTo.mp (q.1 (mem_filter.mp i).1)
  exact congrArg Nat.cast (analyticOrderNatAt_riemannZeta_star a b)

theorem signed_bill :
    ∀ᶠ N : ℝ in atTop, Thin N → ∀ {d : ℝ} {S : Finset ℂ}, d ∈ Set.Icc (16/100:ℝ) 1 →
      zone N d S → bill N S ≤ N^(39976/10000*d+11*Locality.e) := by
  filter_upwards [positive_bill,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop pos_e).eventually_ge_atTop 4] with N g n a thin d S e q
  let A := S.filter (fun z => 0 ≤ z.im)
  let B := S.filter (fun z => z.im ≤ 0)
  have u : A ⊆ S := filter_subset ..
  have v : B ⊆ S := filter_subset ..
  have c (z : ℂ) (i : z ∈ S) : z ∈ A ∨ z ∈ B := by
    rcases le_total 0 z.im with l|l
    · exact Or.inl (mem_filter.mpr ⟨i,l⟩)
    exact Or.inr (mem_filter.mpr ⟨i,l⟩)
  rw [show 39976/10000*d+11*Locality.e=39976/10000*d+10*Locality.e+Locality.e by ring]
  apply two n a
  apply split_bill u v c (g thin e (cut q u) (fun _ i => (mem_filter.mp i).2))
  obtain ⟨b,h⟩ := reflect (cut q v)
  rw [←h]
  apply g thin e b
  intro y i
  obtain ⟨z,j,rfl⟩ := mem_image.mp i
  exact neg_nonneg.mpr (mem_filter.mp j).2

#print axioms positive_bill
#print axioms reflect
#print axioms signed_bill
end

end LocalLegendre.RunFifth
