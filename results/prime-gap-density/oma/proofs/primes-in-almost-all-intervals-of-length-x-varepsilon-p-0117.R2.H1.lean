import OMAReductions.R_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117_R2

-- Credit: @CherryRum

namespace PrimeGapDensity
open Finset Filter Real Asymptotics
open scoped Topology Classical

/-- The first prime is indexed by zero. -/
noncomputable def nthP (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- The gap beginning at the prime of index i. -/
noncomputable def gap (i : ℕ) : ℕ := nthP (i+1) - nthP i

/-- The sum of the squares of the first N gaps. -/
noncomputable def squares (N : ℕ) : ℕ := ∑ i ∈ range N, gap i ^ 2

/-- Integer starting points for which the left-open, right-closed interval is empty of primes. -/
def bad (ε X : ℝ) : Set ℕ := {x : ℕ | 1 ≤ x ∧ (x : ℝ) ≤ X ∧
    ¬ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Set.Ioc (x : ℝ) ((x : ℝ) + (x : ℝ) ^ ε)}

private theorem between {x : ℕ} (hx : 2 ≤ x) :
    ∃ i < x, nthP i ≤ x ∧ x < nthP (i+1) := by
  have h0 : nthP 0 = 2 := Nat.nth_prime_zero_eq_two
  have more (i : ℕ) : i < nthP i :=
    lt_of_lt_of_le (by omega : i < i + 2) (Nat.add_two_le_nth_prime i)
  have h : ∃ j, x < nthP j := ⟨x, more x⟩
  have hj := Nat.find_spec h
  have hjx := Nat.find_min' h (more x)
  have hpos : Nat.find h ≠ 0 := by
    intro he
    rw [he, h0] at hj
    omega
  have hp := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
  refine ⟨Nat.find h - 1, by omega, le_of_not_gt hp, ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]

/-- A long gap is charged at most once per integer point, including the left endpoint. -/
noncomputable def long (T : ℝ) (i : ℕ) : Finset ℕ :=
  if T ≤ gap i then Ico (nthP i) (nthP (i+1)) else ∅

private theorem charge {T : ℝ} (hT : 0 < T) (N : ℕ) :
    (((range N).biUnion (long T)).card : ℝ) ≤ (squares N : ℝ) / T := by
  rw [le_div_iff₀ hT]
  have g : ((range N).biUnion (long T)).card ≤ ∑ i ∈ range N, (long T i).card :=
    card_biUnion_le
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g) hT.le).trans ?_
  rw [squares, Nat.cast_sum, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.cast_pow]
  unfold long
  split_ifs with h
  · rw [Nat.card_Ico, ← gap, sq]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · simp

/-- Split the starts at √X. Every larger bad start belongs to a gap of length
at least X^(ε/2), including the last gap when its right endpoint exceeds X. -/
theorem count {ε X : ℝ} (he : 0 < ε) (hX : 1 ≤ X) :
    ((bad ε X).ncard : ℝ) ≤ √X + (squares ⌊X⌋₊ : ℝ) / X ^ ((1/2 : ℝ) * ε) := by
  have h0 : 0 < X := zero_lt_one.trans_le hX
  have h1 : 1 ≤ √X := Real.one_le_sqrt.mpr hX
  let T := X ^ ((1/2 : ℝ) * ε)
  let B := (range ⌊X⌋₊).biUnion (long T)
  have sub : bad ε X ⊆ (↑(Icc 1 ⌊√X⌋₊ ∪ B) : Set ℕ) := by
    rintro x ⟨hp,hx,hempty⟩
    apply mem_union.mpr
    by_cases small : (x : ℝ) ≤ √X
    · exact Or.inl (mem_Icc.mpr ⟨hp,Nat.le_floor small⟩)
    right
    have hx' : (1:ℝ) < x := lt_of_le_of_lt h1 (not_le.mp small)
    obtain ⟨i,hi,hl,hr⟩ := between (x := x) (by exact_mod_cast hx')
    have hnext : (x : ℝ) + (x : ℝ) ^ ε < nthP (i+1) := by
      by_contra! e
      exact hempty ⟨nthP (i+1), Nat.prime_nth_prime _, Nat.cast_lt.mpr hr, e⟩
    have hgap : T ≤ gap i := by
      have t : T ≤ (x : ℝ) ^ ε := by
        dsimp [T]
        rw [Real.rpow_mul h0.le, ← Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (not_le.mp small).le he.le
      rw [gap, Nat.cast_sub (hl.trans hr.le)]
      have hleft : (nthP i : ℝ) ≤ x := Nat.cast_le.mpr hl
      linarith
    refine mem_biUnion.mpr ⟨i, mem_range.mpr (hi.trans_le (Nat.le_floor hx)), ?_⟩
    simpa only [long, hgap, ↓reduceIte, mem_Ico] using And.intro hl hr
  have a := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset] at a
  have u := a.trans (card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at u
  have v : ((bad ε X).ncard : ℝ) ≤ (⌊√X⌋₊ : ℝ) + B.card := by exact_mod_cast u
  exact v.trans (add_le_add (Nat.floor_le (Real.sqrt_nonneg _))
    (charge (Real.rpow_pos_of_pos h0 _) _))

end PrimeGapDensity

theorem OMA.solution : OMA.R_primes_in_almost_all_intervals_of_length_x_varepsilon_p_0117_R2.H1 := by
  intro ε X he hX
  exact PrimeGapDensity.count he hX
