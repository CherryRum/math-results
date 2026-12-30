import Extremal
import RunImotojimaResult

/-!
General cardinality version and quantitative stability for Toad defect.
-/
namespace ToadExtremal
open Finset LocalLegendre
open RunHahajima (defect sums products toad)
open RunImotojima (template fits band capacity)
set_option maxHeartbeats 1200000
variable {A : Finset ℕ} {M k E q : ℕ}

/-- Parameter for the initial even run. -/
def width (M k : ℕ) := 2*(k-(M+1)/2)
def model (M k : ℕ) := template M (width M k)
def window (M k : ℕ) := (Ioo M (2*k)).filter Nat.Prime

/-- The exact sufficient dyadic capacity used here. -/
def enough (M k : ℕ) := fits M (width M k) ∧ capacity M (width M k)

theorem enough_of_square (h : k ≤ M) (s : (M+1)/2 < k)
    (g : 4*M ≤ (width M k+1)^2) : enough M k := by
  let E := width M k
  have w : E = 2*(k-(M+1)/2) := rfl
  have e : E%2 = 0 := by omega
  have f : fits M E := ⟨by omega,by omega,e⟩
  refine ⟨f,Nat.log 2 E,Nat.pow_log_le_self _ (by omega),?_⟩
  have t := Nat.lt_pow_succ_log_self (show 1<2 by norm_num) E
  rw [pow_succ'] at t
  have r : E + 2 ≤ 2 * 2^Nat.log 2 E := by omega
  have l := Nat.mul_le_mul_right E r
  change 4*M ≤ (E+1)^2 at g
  change 2*M ≤ 2^Nat.log 2 E * E
  nlinarith only [l,g]

theorem width_props (f : fits M (width M k)) :
    threshold M (width M k) = k ∧ band M (width M k) = window M k := by
  have x := f.1
  have y := f.2.1
  unfold width at x y
  constructor
  · unfold threshold width; omega
  ext q
  rw [band,window,mem_filter,mem_filter,mem_Ioc,mem_Ioo]
  by_cases h : q.Prime
  · by_cases b : M < q
    · have o := Nat.odd_iff.mp (h.odd_of_ne_two (by omega))
      unfold width
      exact and_congr (by omega) Iff.rfl
    simp [b]
  simp [h]

theorem model_props (w : enough M k) :
    model M k ⊆ Icc 1 M ∧ (model M k).card = k ∧ defect (model M k) = window M k :=
  ⟨filter_subset _ _, (card_template w.1).trans (width_props w.1).1,
    (RunImotojima.identity w.1 w.2).trans (width_props w.1).2⟩

/-- The following inclusion holds without a lower restriction on k. -/
theorem window_forced (a : A ⊆ Icc 1 M) (s : k ≤ A.card) :
    window M k ⊆ defect A := by
  intro q e
  obtain ⟨i,p⟩ := mem_filter.mp e
  obtain ⟨b,v⟩ := mem_Ioo.mp i
  have z := lower a b p
  exact defect_iff.mpr (by omega)

theorem least_window (w : enough M k) :
    IsLeast {D : Finset ℕ | ∃ A : Finset ℕ, A ⊆ Icc 1 M ∧ k ≤ A.card ∧ defect A = D}
      (window M k) := by
  obtain ⟨a,s,e⟩ := model_props w
  refine ⟨⟨model M k,a,s.ge,e⟩,?_⟩
  rintro _ ⟨A,b,c,rfl⟩
  exact window_forced b c

theorem model_profile (w : enough M k) (q : ℕ) :
    failures (model M k) q = if q ∈ window M k then 2*k+1-q else 0 := by
  split_ifs with h
  · rw [←(width_props w.1).2] at h
    obtain ⟨i,p⟩ := mem_filter.mp h
    obtain ⟨b,v⟩ := mem_Ioc.mp i
    exact (exact_failures w.1 b v p).trans (by rw [(width_props w.1).1])
  have z : q ∉ defect (model M k) := (model_props w).2.2.symm ▸ h
  rw [defect_iff] at z
  omega

theorem model_minimizes (w : enough M k) (a : A ⊆ Icc 1 M) (s : k ≤ A.card) (q : ℕ) :
    failures (model M k) q ≤ failures A q := by
  rw [model_profile w q]
  split_ifs with h
  · obtain ⟨i,p⟩ := mem_filter.mp h
    have z := lower a (mem_Ioo.mp i).1 p
    omega
  omega

/-- Any finite sum with nonnegative integer weights is minimized at once. -/
theorem minimum_weight (w : enough M k) (B : Finset ℕ) (g : ℕ → ℕ) :
    IsLeast {r : ℕ | ∃ A : Finset ℕ, A ⊆ Icc 1 M ∧ k ≤ A.card ∧
        (∑ q ∈ B, g q * failures A q) = r}
      (∑ q ∈ B, g q * (if q ∈ window M k then 2*k+1-q else 0)) := by
  obtain ⟨a,s,_⟩ := model_props w
  refine ⟨⟨model M k,a,s.ge,?_⟩,?_⟩
  · exact sum_congr rfl fun q _ => congrArg (g q * ·) (model_profile w q)
  rintro _ ⟨A,b,c,rfl⟩
  refine sum_le_sum fun q _ => Nat.mul_le_mul_left _ ?_
  rw [←model_profile w]
  exact model_minimizes w b c q

/-- General interval version of the Legendre equivalence. -/
theorem prime_iff (w : enough M k) :
    (∃ q : ℕ, q.Prime ∧ M < q ∧ q < 2*k) ↔
      ∀ A : Finset ℕ, A ⊆ Icc 1 M → toad A → A.card < k := by
  constructor
  · rintro ⟨q,p,b,v⟩ A a g
    by_contra! h
    have m : q ∈ window M k := mem_filter.mpr ⟨mem_Ioo.mpr ⟨b,v⟩,p⟩
    have z := mem_sdiff.mp (window_forced a h m)
    exact z.2 (g.2.2 z.1)
  intro h
  obtain ⟨a,s,e⟩ := model_props w
  by_contra b
  have u : toad (model M k) := by
    refine ⟨⟨_,(RunImotojima.standard w.1).2.1⟩,fun _ v => (mem_Icc.mp (a v)).1,?_⟩
    intro q v
    by_contra l
    have m : q ∈ defect (model M k) := mem_sdiff.mpr ⟨v,l⟩
    rw [e] at m
    obtain ⟨i,p⟩ := mem_filter.mp m
    exact b ⟨q,p,mem_Ioo.mp i⟩
  exact s.ge.not_gt (h _ a u)

#print axioms enough_of_square
#print axioms model_props
#print axioms window_forced
#print axioms least_window
#print axioms model_profile
#print axioms model_minimizes
#print axioms minimum_weight
#print axioms prime_iff
end ToadExtremal
