import Conjectures.Goldbach.LocalLegendreRunHarvestResult

/-! Uniform transfers from a bound on the number of prime-free rows. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace LocalLegendre.RunAllStarts
open RunFifth (missing)

def width (N : ℕ) := ⌊(N:ℝ)^(1/5:ℝ)⌋₊

def bound (N : ℕ) := (N:ℝ)^(39973/200000:ℝ)

def occupied (m : ℕ) := ∃ p : ℕ, p.Prime ∧ m^2 < p ∧ p < (m+1)^2

def missed (N K h : ℕ) := (Ico N (N+K)).filter fun x => ¬occupied (x+h)

theorem shift_card (N h : ℕ) :
    (missed N (width N) h).card ≤ (missing (N+h) (width (N+h))).card := by
  have w : width N ≤ width (N+h) :=
    Nat.floor_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_add_right N h)
      (by norm_num))
  apply card_le_card_of_injOn (fun n => n+h)
  · intro n hn
    obtain ⟨l,r⟩ := mem_filter.mp hn
    have a := mem_Ico.mp l
    exact mem_filter.mpr ⟨mem_Ico.mpr (by change N+h ≤ n+h ∧ n+h < N+h+width (N+h); omega),r⟩
  · intro a _ b _ e
    exact Nat.add_right_cancel e

theorem scaled_bound {N h : ℕ} (i : h ≤ N) : bound (N+h) ≤ 2 * bound N := by
  unfold bound
  have hn : ((N+h:ℕ):ℝ) ≤ 2 * N := by push_cast; exact_mod_cast (by omega : N+h ≤ 2*N)
  have p := Real.rpow_le_rpow (by positivity) hn (by norm_num : (0:ℝ) ≤ 39973/200000)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at p
  refine p.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)

theorem transfer
    (h : ∀ᶠ M : ℕ in atTop, ((missing M (width M)).card : ℝ) ≤ bound M) :
    ∀ᶠ N : ℕ in atTop, ∀ H : Finset ℕ, (∀ d ∈ H, d ≤ N) →
      ∃ S : Finset ℕ, S ⊆ Ico N (N+width N) ∧
        (width N : ℝ) ≤ S.card + 2 * (H.card : ℝ) * bound N ∧
        ∀ x ∈ S, ∀ d ∈ H, occupied (x+d) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop L] with N n H HN
  let BAD := H.biUnion (missed N (width N))
  have sub : BAD ⊆ Ico N (N+width N) := by
    intro x hx
    obtain ⟨d,_,a⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp a).1
  have c : (BAD.card:ℝ) ≤ 2 * (H.card:ℝ) * bound N := by
    calc
      _ ≤ ∑ d ∈ H, ((missed N (width N) d).card:ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _d ∈ H, 2 * bound N := by
        refine sum_le_sum fun d hd => ?_
        exact (Nat.cast_le.mpr (shift_card N d)).trans
          ((hL (N+d) (by omega)).trans (scaled_bound (HN d hd)))
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  refine ⟨Ico N (N+width N) \ BAD,sdiff_subset,?_,?_⟩
  · have z := add_le_add_right c (((Ico N (N+width N) \ BAD).card):ℝ)
    rw [← Nat.cast_add,card_sdiff_add_card_eq_card sub,Nat.card_Ico, Nat.add_sub_cancel_left] at z
    exact z
  · intro x hx d hd
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    by_contra e
    exact b (mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨a,e⟩⟩)

theorem many {N : ℕ} (n : 1 ≤ N) (w : 2 ≤ (N:ℝ)^(1/5:ℝ))
    {H S : Finset ℕ} (small : 8 * (H.card:ℝ) ≤ (N:ℝ)^(27/200000:ℝ))
    (s : (width N : ℝ) ≤ S.card + 2 * (H.card:ℝ) * bound N) :
    width N ≤ 2*S.card := by
  have p : 0 < (N:ℝ) := by exact_mod_cast n
  have a := mul_le_mul_of_nonneg_right small (show 0 ≤ bound N by unfold bound; positivity)
  have e : (N:ℝ)^(27/200000:ℝ) * bound N = (N:ℝ)^(1/5:ℝ) := by
    unfold bound
    rw [← Real.rpow_add p]
    norm_num
  rw [e] at a
  have f : (N:ℝ)^(1/5:ℝ) < (width N:ℝ)+1 := Nat.lt_floor_add_one _
  suffices (width N:ℝ) ≤ 2*(S.card:ℝ) by exact_mod_cast this
  linarith only [a,s,w,f]

theorem initial
    (h : ∀ᶠ M : ℕ in atTop, ((missing M (width M)).card : ℝ) ≤ bound M) :
    ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, N ≤ m ∧ m ≤ N+⌊bound N⌋₊ ∧ occupied m := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [h, eventually_ge_atTop (1:ℕ),
    t.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<27/200000)).eventually_ge_atTop 2)]
    with N b n s
  have p : 1 ≤ (N:ℝ) := by exact_mod_cast n
  have u : 1 ≤ bound N := Real.one_le_rpow p (by norm_num)
  have v := mul_le_mul_of_nonneg_right s (zero_le_one.trans u)
  change 2 * bound N ≤ (N:ℝ)^(27/200000:ℝ) * bound N at v
  have e : (N:ℝ)^(27/200000:ℝ) * bound N = (N:ℝ)^(1/5:ℝ) := by
    unfold bound
    rw [← Real.rpow_add (zero_lt_one.trans_le p)]
    norm_num
  rw [e] at v
  have k : ⌊bound N⌋₊+1 ≤ width N := by
    apply Nat.le_floor
    push_cast
    linarith only [v,u,Nat.floor_le (zero_le_one.trans u)]
  by_contra a
  have sub : Ico N (N+(⌊bound N⌋₊+1)) ⊆ missing N (width N) := by
    intro m hm
    obtain ⟨l,r⟩ := mem_Ico.mp hm
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,fun j => a ⟨m,l,by omega,j⟩⟩
  have z := (Nat.cast_le.mpr (card_le_card sub)).trans b
  rw [Nat.card_Ico, Nat.add_sub_cancel_left,Nat.cast_add,Nat.cast_one] at z
  exact not_lt.mpr z (Nat.lt_floor_add_one _)

#print axioms initial
#print axioms many
#print axioms shift_card
#print axioms scaled_bound
#print axioms transfer
end LocalLegendre.RunAllStarts
