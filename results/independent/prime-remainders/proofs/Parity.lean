import Mathlib

/-! The relevant declarations from RunNoriPrimes and RunNoriIndex, isolated
    from the rest of the project. All their proof bodies are retained. -/
noncomputable section
namespace LocalLegendre.RunNori
open Finset Filter Real
open scoped Topology Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {a : ℝ}

def nthP (i : ℕ) := Nat.nth Nat.Prime i
def gap (i : ℕ) := nthP (i+1) - nthP i
theorem strict : StrictMono nthP := Nat.nth_strictMono Nat.infinite_setOfPred_prime

def upper (a : ℝ) (N : ℕ) := a*N*log N

theorem log_upper (p : 0 < a) :
    Tendsto (fun N : ℕ => log (upper a N)/log N) atTop (𝓝 1) := by
  have y := tendsto_natCast_atTop_atTop (R:=ℝ)
  have v := tendsto_log_atTop.comp y
  have f := ((tendsto_const_nhds (x:=log a)).div_atTop v).add_const 1
  have r := f.add (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp v)
  rw [zero_add,add_zero] at r
  refine r.congr' ?_
  filter_upwards [y.eventually_gt_atTop 1] with N h
  have k := log_pos h
  have l := zero_lt_one.trans h
  change log a/log N + 1 + log (log N)/log N = _
  rw [upper,log_mul (by positivity) k.ne',log_mul p.ne' l.ne']
  field_simp

theorem count_limit (p : 0 < a) :
    Tendsto (fun N : ℕ => (Nat.primeCounting ⌊upper a N⌋₊:ℝ)/N) atTop (𝓝 a) := by
  have y := tendsto_natCast_atTop_atTop (R:=ℝ)
  have z : Tendsto (upper a) atTop atTop :=
    (y.const_mul_atTop p).atTop_mul_atTop₀ (tendsto_log_atTop.comp y)
  have pnt := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x h
    exact div_ne_zero (by linarith) (log_pos h).ne')).mp Nat.isEquivalent_primeCounting
  have m := (pnt.comp z).mul ((tendsto_const_nhds (x:=a)).div (log_upper p) one_ne_zero)
  rw [one_mul,div_one] at m
  refine m.congr' ?_
  filter_upwards [y.eventually_gt_atTop 1,z.eventually_gt_atTop 1] with N h u
  have k := log_pos h
  have i := log_pos u
  have l := zero_lt_one.trans h
  have f := zero_lt_one.trans u
  change (Nat.primeCounting ⌊upper a N⌋₊:ℝ)/(upper a N / log (upper a N)) *
    (a/(log (upper a N)/log N)) = _
  field_simp
  unfold upper
  ring

theorem nth_limit (v : 1 < a) :
    ∀ᶠ N : ℕ in atTop, (nthP N:ℝ) ≤ a*N*log N ∧ log (nthP N) ≤ a*log N := by
  have p := zero_lt_one.trans v
  filter_upwards [(count_limit p).eventually (lt_mem_nhds v),(log_upper p).eventually (gt_mem_nhds v),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop 1] with N c u m
  have l := zero_lt_one.trans m
  have w := (one_lt_div l).mp c
  have k : N < Nat.primeCounting ⌊upper a N⌋₊ := by exact_mod_cast w
  have h : nthP N ≤ ⌊upper a N⌋₊ := by
    by_contra! f
    have r := Nat.monotone_primeCounting' (show ⌊upper a N⌋₊+1 ≤ nthP N from f)
    rw [nthP,Nat.primeCounting'_nth_eq] at r
    exact k.not_ge r
  have j : (nthP N:ℝ) ≤ upper a N := (Nat.cast_le.mpr h).trans
    (Nat.floor_le (by unfold upper;have := log_pos m;positivity))
  have t : 0 < (nthP N:ℝ) := Nat.cast_pos.mpr (Nat.prime_nth_prime N).pos
  exact ⟨j,(log_le_log t j).trans ((div_lt_iff₀ (log_pos m)).mp u).le⟩

#print axioms log_upper
#print axioms count_limit
#print axioms nth_limit
end LocalLegendre.RunNori

end


/-! For the question of Shalom (28 March 2018) and OEIS A182126.
    Index i=0 is the first residue. No RH term and no prime gap conjecture. -/
noncomputable section
namespace History.Parity
open Filter Finset Real LocalLegendre.RunNori
open scoped Topology Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

def value (i : ℕ) := (nthP i * nthP (i+1)) % nthP (i+2)
def span (i : ℕ) := nthP (i+2) - nthP i
def expected (i : ℕ) := span i * gap (i+1)
def fails (N : ℕ) := (range N).filter fun i => value i ≠ expected i
def odds (N : ℕ) := ((range N).filter fun i => Odd (value i)).card
def evens (N : ℕ) := ((range N).filter fun i => Even (value i)).card
def quotient (N : ℕ) : ℝ := (odds N:ℝ) / evens N

theorem add_counts (N : ℕ) : odds N + evens N = N := by
  simpa [odds,evens,Nat.not_odd_iff_even] using
    (range N).card_filter_add_card_filter_not (fun i => Odd (value i))

theorem criterion (i : ℕ) : value i = expected i ↔ expected i < nthP (i+2) := by
  have u : nthP i ≤ nthP (i+2) := strict.monotone (by omega)
  have v : nthP (i+1) ≤ nthP (i+2) := strict.monotone (by omega)
  have h : value i = expected i % nthP (i+2) := by
    unfold value
    change _ ≡ _ [MOD nthP (i+2)]
    rw [Nat.modEq_iff_dvd]
    unfold expected span gap
    rw [Nat.cast_mul, Nat.cast_sub u, Nat.cast_sub v, Nat.cast_mul]
    refine ⟨(nthP (i+2):ℤ) - nthP i - nthP (i+1), ?_⟩
    ring
  rw [h]
  exact ⟨fun e => e.symm.trans_lt (Nat.mod_lt _ (show 0 < nthP (i+2) from (Nat.prime_nth_prime _).pos)),
    Nat.mod_eq_of_lt⟩

theorem evenGap (i : ℕ) : Even (gap (i+1)) := by
  have y (n : ℕ) (hn : 1 ≤ n) : Odd (nthP n) := by
    exact (Nat.prime_nth_prime n).odd_of_ne_two
      (by have := Nat.add_two_le_nth_prime n; omega)
  unfold gap
  obtain ⟨k,a⟩ := y (i+1+1) (by omega)
  obtain ⟨m,b⟩ := y (i+1) (by omega)
  exact ⟨k-m,by omega⟩

theorem odd_le (N : ℕ) : odds N ≤ (fails N).card := by
  apply card_le_card
  intro i hi
  obtain ⟨j,v⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨j, fun e => ?_⟩
  rw [e] at v
  exact (Nat.not_even_iff_odd.mpr v) ((evenGap i).mul_left _)

theorem prime_le (N : ℕ) :
    ((range N).filter fun i => (value i).Prime).card ≤ (fails N).card := by
  apply card_le_card
  intro i hi
  obtain ⟨j,v⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨j, fun e => ?_⟩
  rw [e] at v
  have l : nthP i < nthP (i+1) := strict (Nat.lt_succ_self i)
  have r : nthP (i+1) < nthP (i+2) := strict (Nat.lt_succ_self (i+1))
  have p : 1 < span i := by unfold span; omega
  have g : 1 < gap (i+1) := by
    obtain ⟨m,hm⟩ := evenGap i
    change 1 < nthP (i+2) - nthP (i+1)
    change nthP (i+2) - nthP (i+1) = m+m at hm
    omega
  exact Nat.not_prime_mul p.ne' g.ne' v

def root (i : ℕ) := √(nthP i : ℝ)

theorem toll {i : ℕ} (h : value i ≠ expected i) : 1 ≤ 2*(root (i+2)-root i) := by
  have w := not_lt.mp (mt (criterion i).mpr h)
  have x : gap (i+1) ≤ span i := Nat.sub_le_sub_left (strict (Nat.lt_succ_self i)).le _
  have z : nthP (i+2) ≤ (span i)^2 := w.trans (by
    rw [sq]; exact Nat.mul_le_mul_left _ x)
  have j : nthP i ≤ nthP (i+2) := strict.monotone (by omega)
  have b : root (i+2) ≤ (nthP (i+2):ℝ) - nthP i := by
    rw [← Nat.cast_sub j]
    exact (Real.sqrt_le_iff).mpr ⟨by positivity,by exact_mod_cast z⟩
  have e (n : ℕ) : root n ^ 2 = nthP n := Real.sq_sqrt (by positivity)
  have t : 0 < root (i+2) := Real.sqrt_pos.mpr (by
    exact_mod_cast (show 0 < nthP (i+2) from (Nat.prime_nth_prime _).pos))
  apply le_of_mul_le_mul_left _ t
  nlinarith only [b,e i,e (i+2),sq_nonneg (root (i+2)-root i)]

theorem bound (N : ℕ) : ((fails N).card:ℝ) ≤ 4*root (N+1) := by
  have h : ∑ i ∈ range N, (root (i+2)-root i) =
      root (N+1) + root N - root 1 - root 0 := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ,ih]; ring
  have j : root N ≤ root (N+1) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (strict (Nat.lt_succ_self _)).le)
  calc
    _ = ∑ _i ∈ fails N, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ fails N, 2*(root (i+2)-root i) :=
      sum_le_sum fun _ t => toll (mem_filter.mp t).2
    _ ≤ ∑ i ∈ range N, 2*(root (i+2)-root i) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      intro i _ _
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr (strict.monotone (by omega : i ≤ i+2)))))
    _ ≤ _ := by
      rw [← mul_sum,h]
      linarith [show 0 ≤ root 1 from Real.sqrt_nonneg _,show 0 ≤ root 0 from Real.sqrt_nonneg _]

theorem root_limit : Tendsto (fun N : ℕ => root (N+1) / N) atTop (𝓝 0) := by
  have z := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have zz : Tendsto (fun n : ℕ => log (n:ℝ)/n) atTop (𝓝 0) := z
  have v : Tendsto (fun n : ℕ => 8*(log ((n+1:ℕ):ℝ)/(n+1:ℕ))) atTop (𝓝 0) := by
    simpa using (((tendsto_add_atTop_iff_nat 1).mpr zz).const_mul 8)
  have u := v.sqrt
  rw [Real.sqrt_zero] at u
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
  · exact Eventually.of_forall fun n => div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have f : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [f.eventually (nth_limit (a:=2) (by norm_num)),eventually_gt_atTop 0]
    with n b hn
  change √(nthP (n+1):ℝ)/n ≤ √(8*(log ((n+1:ℕ):ℝ)/(n+1:ℕ)))
  have p : 0 < (n:ℝ) := by positivity
  have l := Real.log_nonneg (show (1:ℝ) ≤ (n+1:ℕ) by exact_mod_cast (Nat.le_add_left 1 n))
  rw [← Real.sqrt_sq p.le] -- rewrite the denominator
  rw [← Real.sqrt_div (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have r : ((n+1:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (by omega : n+1 ≤ 2*n)
  have s := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r 2) l
  have c : (nthP (n+1):ℝ) ≤ 2*(n+1:ℕ)*log (n+1:ℕ) := b.1
  nlinarith only [s,mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) (n+1))]

theorem density : Tendsto (fun N : ℕ => (odds N:ℝ)/N) atTop (𝓝 0) := by
  have t := root_limit.const_mul 4
  rw [mul_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
  · intro n; positivity
  intro n
  change (odds n:ℝ)/n ≤ 4 * (root (n+1) / n)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((Nat.cast_le.mpr (odd_le n)).trans (bound n)) (by positivity)

theorem ratio_limit : Tendsto quotient atTop (𝓝 0) := by
  have v : Tendsto (fun n : ℕ => (evens n:ℝ)/n) atTop (𝓝 1) := by
    have u := density.const_sub 1
    rw [sub_zero] at u
    refine u.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have t : (odds n:ℝ) + evens n = n := by exact_mod_cast add_counts n
    field_simp
    linarith
  have t := density.div v one_ne_zero
  rw [zero_div] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0) _ _

theorem rise : quotient 4 = 1 ∧ quotient 5 = 3/2 := by
  have h0 : nthP 0 = 2 := (2).nth_count (by decide : (2).Prime)
  have h1 : nthP 1 = 3 := (3).nth_count (by decide : (3).Prime)
  have h2 : nthP 2 = 5 := (5).nth_count (by decide : (5).Prime)
  have h3 : nthP 3 = 7 := (7).nth_count (by decide : (7).Prime)
  have h4 : nthP 4 = 11 := (11).nth_count (by decide : (11).Prime)
  have h5 : nthP 5 = 13 := (13).nth_count (by decide : (13).Prime)
  have h6 : nthP 6 = 17 := (17).nth_count (by decide : (17).Prime)
  have t : ∀ n, odds (n+1) = odds n + if Odd (value n) then 1 else 0 := by
    intro n
    simp [odds,range_add_one,filter_insert,apply_ite Finset.card,card_insert_of_notMem]
    split <;> simp
  have z : odds 0 = 0 := by simp [odds]
  have r : odds 4 = 2 ∧ odds 5 = 3 := by
    have i1 : odds 1 = 1 := by rw [t 0, z]; norm_num [value,h0,h1,h2,Nat.odd_iff]
    have i2 : odds 2 = 2 := by rw [t 1, i1]; norm_num [value,h1,h2,h3,Nat.odd_iff]
    have i3 : odds 3 = 2 := by rw [t 2, i2]; norm_num [value,h2,h3,h4,Nat.odd_iff]
    have i4 : odds 4 = 2 := by rw [t 3, i3]; norm_num [value,h3,h4,h5,Nat.odd_iff]
    exact ⟨i4, by rw [t 4, i4]; norm_num [value,h4,h5,h6,Nat.odd_iff]⟩
  have a := add_counts 4
  have b := add_counts 5
  rw [r.1] at a
  rw [r.2] at b
  norm_num [quotient,r.1,r.2,show evens 4 = 2 by omega,show evens 5 = 2 by omega]

#print axioms rise
#print axioms prime_le
#print axioms bound
#print axioms ratio_limit
end History.Parity
