import Conjectures.Goldbach.LocalLegendreSlidingVariance
import AnalyticNumberTheory.SieveMethods.BrunTitchmarshFull

/-! Windows extending past an empty or prime-poor square row still cost
variance, because only their exterior segment can supply additional primes. -/
noncomputable section
open Finset Classical Real
namespace LocalLegendre.BlockTrace
open IntervalSieve AnalyticNumberTheory.SieveMethods

def rowPart (n H : ℕ) (μ : ℝ) :=
  ∑a∈Ico (n^2) ((n+1)^2),(μ-(shortCount a H:ℝ))^2

theorem parts (N K H : ℕ) (μ : ℝ) :
    ∑i∈range K,rowPart (N+i) H μ=blockEnergy N K H μ := by
  induction K with
  | zero => simp [blockEnergy]
  | succ k ih =>
    rw [sum_range_succ,ih]
    exact sum_Ico_consecutive _ (Nat.pow_le_pow_left (Nat.le_add_right ..) 2)
      (Nat.pow_le_pow_left (Nat.le_succ _) 2)

private theorem window_cap {n a H J : ℕ} (lo : n^2≤a) (hi : a+H≤n^2+2*n+J) :
    shortCount a H≤rowPrimes n+shortCount (n^2+2*n) J := by
  let P := (interval (n^2) (2*n)).filter Nat.Prime
  let Q := (interval (n^2+2*n) J).filter Nat.Prime
  have sub : (interval a H).filter Nat.Prime⊆P∪Q := by
    intro p hp
    obtain ⟨mem,prime⟩ := mem_filter.mp hp
    obtain ⟨l,u⟩ := mem_Ioc.mp mem
    by_cases left : p≤n^2+2*n
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo.trans_lt l,left⟩,prime⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,u.trans hi⟩,prime⟩)
  exact (card_le_card sub).trans (card_union_le P Q)

private theorem sq_cost {μ b : ℝ} {c : ℕ} (hc : (c:ℝ)≤b) :
    (max 0 (μ-b))^2≤(μ-(c:ℝ))^2 := by
  rcases le_total (μ-b) 0 with neg|pos
  · simpa [max_eq_left neg] using sq_nonneg (μ-(c:ℝ))
  · rw [max_eq_right pos]; exact pow_le_pow_left₀ pos (by linarith) _

/-- Disjoint interior and right-edge starts within a single row. The exterior
prime count is for a fixed interval shared by all J extra starts. -/
theorem fringe_row {n H J : ℕ} {μ B V : ℝ} (fit : H≤2*n) (jh : J≤H)
    (poor : (rowPrimes n:ℝ)≤B) (outside : (shortCount (n^2+2*n) J:ℝ)≤V) :
    (2*n+1-H:ℕ)*(max 0 (μ-B))^2+(J:ℝ)*(max 0 (μ-B-V))^2≤rowPart n H μ := by
  let e := n^2+2*n-H
  let f (a : ℕ) := (μ-(shortCount a H:ℝ))^2
  have core (a : ℕ) (ha : a∈Ico (n^2) (e+1)) : (max 0 (μ-B))^2≤f a := by
    obtain ⟨l,u⟩ := mem_Ico.mp ha
    have raw := window_cap (J:=0) l (show a+H≤n^2+2*n+0 by dsimp [e] at u; omega)
    simp [shortCount,interval] at raw
    exact sq_cost ((Nat.cast_le.mpr raw).trans poor)
  have edge (a : ℕ) (ha : a∈Ico (e+1) (e+1+J)) : (max 0 (μ-B-V))^2≤f a := by
    obtain ⟨l,u⟩ := mem_Ico.mp ha
    dsimp [e] at l u
    have raw := window_cap (n:=n) (J:=J) (a:=a) (H:=H) (by omega) (by omega)
    have h : (shortCount a H:ℝ)≤(rowPrimes n:ℝ)+(shortCount (n^2+2*n) J:ℝ) := by exact_mod_cast raw
    simpa [sub_sub] using sq_cost (μ:=μ) (h.trans (add_le_add poor outside))
  have one := sum_le_sum core
  have two := sum_le_sum edge
  have csize : e+1-n^2=2*n+1-H := by dsimp [e]; omega
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ico,csize,Nat.add_sub_cancel_left] at one two
  have join := sum_Ico_consecutive f (show n^2≤e+1 by dsimp [e]; omega) (Nat.le_add_right (e+1) J)
  have sub : Ico (n^2) (e+1+J)⊆Ico (n^2) ((n+1)^2) := by
    apply Ico_subset_Ico_right
    dsimp [e]; rw [show (n+1)^2=n^2+2*n+1 by ring]; omega
  exact ((add_le_add one two).trans_eq join).trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))

theorem fringe_exceptions {N K H J : ℕ} {μ B V : ℝ} (fit : H≤2*N) (jh : J≤H)
    (outside : ∀i∈range K,(shortCount ((N+i)^2+2*(N+i)) J:ℝ)≤V) :
    let E := (range K).filter (fun i => (rowPrimes (N+i):ℝ)≤B)
    (E.card:ℝ)*((2*N+1-H:ℕ)*(max 0 (μ-B))^2+(J:ℝ)*(max 0 (μ-B-V))^2)≤blockEnergy N K H μ := by
  intro E
  have one (i : ℕ) (hi : i∈E) := fringe_row (H:=H) (μ:=μ) (n:=N+i) (by omega) jh
    (mem_filter.mp hi).2 (outside i (mem_filter.mp hi).1)
  have single (i : ℕ) (hi : i∈E) :
      ((2*N+1-H:ℕ):ℝ)*(max 0 (μ-B))^2+(J:ℝ)*(max 0 (μ-B-V))^2≤rowPart (N+i) H μ := by
    have small : 2*N+1-H≤2*(N+i)+1-H := by omega
    exact (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (sq_nonneg (max 0 (μ-B)))) le_rfl).trans (one i hi)
  have total := sum_le_sum single
  simp only [sum_const,nsmul_eq_mul] at total
  have sub := sum_le_sum_of_subset_of_nonneg (f:=fun i => rowPart (N+i) H μ)
    (show E⊆range K from filter_subset ..) (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  exact (total.trans sub).trans_eq (parts N K H μ)

theorem fringe_test {N K H J : ℕ} {μ V : ℝ} (fit : H≤2*N) (jh : J≤H)
    (outside : ∀i∈range K,(shortCount ((N+i)^2+2*(N+i)) J:ℝ)≤V)
    (budget : blockEnergy N K H μ<(2*N+1-H:ℕ)*(max 0 μ)^2+(J:ℝ)*(max 0 (μ-V))^2) :
    ∀i∈range K, 0<rowPrimes (N+i) := by
  intro i hi
  by_contra! empty
  let E := (range K).filter (fun i => (rowPrimes (N+i):ℝ)≤0)
  have mem : i∈E := mem_filter.mpr ⟨hi,by exact_mod_cast empty⟩
  have one : (1:ℝ)≤E.card := by exact_mod_cast (show 1≤E.card from card_pos.mpr ⟨i,mem⟩)
  have bound := fringe_exceptions (μ:=μ) (B:=0) fit jh outside
  simp only [sub_zero] at bound
  change (E.card:ℝ)*_≤_ at bound
  have le := mul_le_mul_of_nonneg_right one (show 0≤((2*N+1-H:ℕ):ℝ)*(max 0 μ)^2+
      (J:ℝ)*(max 0 (μ-V))^2 by positivity)
  linarith only [le,budget,bound]

end LocalLegendre.BlockTrace
