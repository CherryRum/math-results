import Conjectures.Goldbach.LocalLegendreRunFifthBlock

/-! Cover arbitrary longer intervals, including the terminal remainder. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

section
def offenders (P : ℕ → Prop) (N K : ℕ) : Finset ℕ :=
  (Ico N (N+K)).filter P

def estimate (P : ℕ → Prop) : Prop :=
  ∀ᶠ N : ℕ in atTop, ((offenders P N (span N)).card:ℝ) ≤ (N:ℝ)^badExp

theorem numerical : badExp = 39973/200000 := by
  unfold badExp costExp Locality.e
  norm_num

def saving : ℝ := 27/200000

theorem from_index {P : ℕ → Prop} {N : ℕ} {S : Finset ℕ}
    (h : ∀ i < span N, P (N+i) → i ∈ S) :
    (offenders P N (span N)).card ≤ S.card := by
  apply card_le_card_of_injOn (fun n => n-N)
  · intro n j
    obtain ⟨l,v⟩ := mem_filter.mp j
    obtain ⟨a,b⟩ := mem_Ico.mp l
    exact h (n-N) (by omega) (by rwa [Nat.add_sub_of_le a])
  intro n i m j e
  have l := (mem_Ico.mp (mem_filter.mp i).1).1
  have r := (mem_Ico.mp (mem_filter.mp j).1).1
  change n-N = m-N at e
  omega

theorem empty_estimate (thin : ∀ᶠ N : ℕ in atTop, Thin N) : estimate Spectral.emptyRow := by
  unfold estimate
  filter_upwards [empty_block,thin] with N h t
  specialize h t
  apply le_trans _ h
  apply Nat.cast_le.mpr
  exact from_index (fun i hi e => mem_filter.mpr ⟨mem_range.mpr hi,e⟩)

theorem pay {N : ℕ} (h : 1 ≤ (N:ℝ)) :
    1 ≤ span N ∧ (N:ℝ)^badExp ≤ 2*(span N:ℝ)/(N:ℝ)^saving := by
  have s : 1 ≤ span N := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow h (by norm_num))
  have a : 1 ≤ (span N:ℝ) := by exact_mod_cast s
  have p := zero_lt_one.trans_le h
  refine ⟨s, (le_div_iff₀ (by positivity)).mpr ?_⟩
  rw [←Real.rpow_add p,show badExp+saving=1/5 by rw [numerical]; unfold saving; norm_num]
  have u : (N:ℝ)^(1/5:ℝ) < (span N:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [a,u]

theorem packing {P : ℕ → Prop} (q : estimate P) :
    ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, ((offenders P N K).card:ℝ) ≤
      2*(K:ℝ)/(N:ℝ)^saving + ((N+K:ℕ):ℝ)^badExp := by
  obtain ⟨M,m⟩ := eventually_atTop.mp q
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (1:ℕ)] with N j r
  intro K
  induction K using Nat.strong_induction_on generalizing N with
  | ind K ih =>
    have a : 1 ≤ (N:ℝ) := by exact_mod_cast r
    have p := zero_lt_one.trans_le a
    obtain ⟨s,b⟩ := pay a
    by_cases h : K ≤ span N
    · have sub : offenders P N K ⊆ offenders P N (span N) := by
        intro i hi
        obtain ⟨l,v⟩ := mem_filter.mp hi
        obtain ⟨c,d⟩ := mem_Ico.mp l
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨c,by omega⟩,v⟩
      apply le_trans (Nat.cast_le.mpr (card_le_card sub)) ((m N j).trans ?_)
      apply le_add_of_nonneg_of_le (by positivity)
      exact Real.rpow_le_rpow p.le (by exact_mod_cast Nat.le_add_right N K)
        (by rw [numerical]; norm_num)
    let t := K-span N
    have u : span N + t = K := by unfold t; omega
    have rest := ih t (by omega) (N+span N) (by omega) (by omega)
    rw [show N+span N+t=N+K by omega] at rest
    have sub : offenders P N K ⊆ offenders P N (span N) ∪ offenders P (N+span N) t := by
      intro i hi
      obtain ⟨l,v⟩ := mem_filter.mp hi
      obtain ⟨c,d⟩ := mem_Ico.mp l
      apply mem_union.mpr
      by_cases x : i < N+span N
      · exact Or.inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨c,x⟩,v⟩)
      exact Or.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,v⟩)
    have cover := (card_le_card sub).trans (card_union_le _ _)
    apply le_trans (Nat.cast_le.mpr cover)
    rw [Nat.cast_add]
    have den : (N:ℝ)^saving ≤ ((N+span N:ℕ):ℝ)^saving :=
      Real.rpow_le_rpow p.le (by exact_mod_cast Nat.le_add_right N (span N))
        (by unfold saving; norm_num)
    have z := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*(t:ℝ)) (by positivity) den
    apply (add_le_add ((m N j).trans b) (rest.trans (add_le_add z (le_refl _)))).trans_eq
    calc
      _ = 2*((span N:ℝ)+t)/(N:ℝ)^saving + ((N+K:ℕ):ℝ)^badExp := by ring
      _ = _ := by rw [←Nat.cast_add,u]

#print axioms numerical
#print axioms from_index
#print axioms empty_estimate
#print axioms pay
#print axioms packing
end

section
theorem remainder {N K : ℕ} {u : ℝ} (a : 1 ≤ (N:ℝ)) (p : 0 ≤ u) (v : u ≤ saving)
    (h : (N:ℝ)^(badExp+u) ≤ K) :
    ((N+K:ℕ):ℝ)^badExp ≤ 2*(K:ℝ)/(N:ℝ)^u := by
  let M := max (N:ℝ) (K:ℝ)
  have m : 1 ≤ M := a.trans (le_max_left _ _)
  have mp := zero_lt_one.trans_le m
  have np := zero_lt_one.trans_le a
  have B : badExp+u ≤ 1 := by rw [numerical]; unfold saving at v; linarith only [v]
  have b : 0 ≤ badExp := by rw [numerical]; norm_num
  have d : M^(badExp+u) ≤ K := by
    rcases le_total (K:ℝ) (N:ℝ) with s|s
    · simpa [M,max_eq_left s] using h
    apply (Real.rpow_le_rpow_of_exponent_le m B).trans
    rw [Real.rpow_one]
    exact max_le s le_rfl
  have l : ((N+K:ℕ):ℝ) ≤ 2*M := by
    rw [Nat.cast_add,two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have e2 : (2:ℝ)^badExp ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by linarith only [p,B] : badExp ≤ 1)).trans_eq (Real.rpow_one _)
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul (Real.rpow_le_rpow (by positivity) l b)
    (Real.rpow_le_rpow np.le (show (N:ℝ) ≤ M from le_max_left _ _) p)
    (by positivity) (by positivity)).trans
  rw [Real.mul_rpow (by norm_num) mp.le,mul_assoc,←Real.rpow_add mp]
  exact mul_le_mul e2 d (by positivity) (by norm_num)

theorem uniform {P : ℕ → Prop} (q : estimate P) :
    ∀ᶠ N : ℕ in atTop, ∀ (K : ℕ) (u : ℝ), 0 ≤ u → u ≤ saving →
      (N:ℝ)^(badExp+u) ≤ K → ((offenders P N K).card:ℝ) ≤ 4*(K:ℝ)/(N:ℝ)^u := by
  filter_upwards [packing q,eventually_ge_atTop (1:ℕ)] with N g n K u p v h
  have a : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have np := zero_lt_one.trans_le a
  have l := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*(K:ℝ))
    (by positivity) (Real.rpow_le_rpow_of_exponent_le a v)
  exact (g K).trans ((add_le_add l (remainder a p v h)).trans_eq (by ring))

theorem vacancies (thin : ∀ᶠ N : ℕ in atTop, Thin N) :
    ∀ᶠ N : ℕ in atTop, ∀ (K : ℕ) (u : ℝ), 0 ≤ u → u ≤ 27/200000 →
      (N:ℝ)^(39973/200000+u) ≤ K →
      (((Ico N (N+K)).filter fun n => ¬∃ p : ℕ, p.Prime ∧ n^2 < p ∧ p < (n+1)^2).card:ℝ)
        ≤ 4*(K:ℝ)/(N:ℝ)^u := by
  rw [←numerical]
  filter_upwards [uniform (empty_estimate thin)] with N g K u p v h
  apply le_trans _ (g K u p v h)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n m
  exact mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2⟩

#print axioms remainder
#print axioms uniform
#print axioms vacancies
end

end LocalLegendre.RunFifth
