import Conjectures.Goldbach.LocalLegendreBlockTrace
import Mathlib.Algebra.Order.Chebyshev

/-! Test prime-poor square rows with all the length-H intervals wholly
contained in a row. The global quantity has unrestricted integer starting
points and no factorization-based candidate set. -/
noncomputable section
open Finset Classical
namespace LocalLegendre.BlockTrace
open IntervalSieve

def shortCount (a H : ℕ) := ((interval a H).filter Nat.Prime).card

def starts (n H : ℕ) := Icc (n^2) (n^2+2*n-H)

def localEnergy (n H : ℕ) (μ : ℝ) :=
  ∑a∈starts n H,(μ-(shortCount a H:ℝ))^2

def blockEnergy (N K H : ℕ) (μ : ℝ) :=
  ∑a∈Ico (N^2) ((N+K)^2),(μ-(shortCount a H:ℝ))^2

private theorem starts_card {n H : ℕ} (fit : H≤2*n) :
    (starts n H).card=2*n+1-H := by rw [starts,Nat.card_Icc]; omega

/-- When all windows in one square row are used, a single prime can be
counted at most H times, including at either edge. -/
theorem incidences {n H : ℕ} (fit : H≤2*n) :
    (∑a∈starts n H, shortCount a H)≤H*rowPrimes n := by
  let P := (interval (n^2) (2*n)).filter Nat.Prime
  let A := starts n H
  have matchCount (a : ℕ) (ha : a∈A) : shortCount a H=(P.filter (fun p => p∈interval a H)).card := by
    apply congrArg Finset.card
    ext p
    have lo : n^2≤a := (mem_Icc.mp ha).1
    have endBound : a+H≤n^2+2*n := (Nat.le_sub_iff_add_le (by omega : H≤n^2+2*n)).mp (mem_Icc.mp ha).2
    change (p∈(Ioc a (a+H)).filter Nat.Prime) ↔ _
    simp only [P,interval,mem_filter,mem_Ioc]
    exact ⟨fun ⟨⟨l,u⟩,pr⟩ => ⟨⟨⟨lo.trans_lt l,u.trans endBound⟩,pr⟩,l,u⟩,
      fun ⟨⟨_,pr⟩,l,u⟩ => ⟨⟨l,u⟩,pr⟩⟩
  have each (p : ℕ) : (A.filter (fun a => p∈interval a H)).card≤H := by
    conv_rhs => rw [←card_range H]
    apply card_le_card_of_injOn (fun a => p-(a+1))
    · intro a ha
      obtain ⟨low,high⟩ := mem_Ioc.mp (mem_filter.mp ha).2
      apply mem_range.mpr
      change p-(a+1)<H
      omega
    · intro a ha b hb h
      obtain ⟨low,_⟩ := mem_Ioc.mp (mem_filter.mp ha).2
      obtain ⟨low',_⟩ := mem_Ioc.mp (mem_filter.mp hb).2
      dsimp only at h
      omega
  calc ∑a∈A,shortCount a H = ∑a∈A,∑p∈P,if p∈interval a H then 1 else 0 := by
         apply sum_congr rfl; intro a ha
         rw [matchCount a ha,sum_boole]; simp
       _ = ∑p∈P,(A.filter (fun a => p∈interval a H)).card := by
         rw [sum_comm]; simp only [sum_boole,Nat.cast_id]
       _ ≤ ∑_p∈P,H := sum_le_sum (fun p _ => each p)
       _ = _ := by simp [P,rowPrimes,Nat.mul_comm]

/-- Jensen's inequality turns a shortfall d in the mean window count
into a lower bound for the actual unnormalized second moment. -/
theorem poor_row_energy {n H : ℕ} {μ d : ℝ} (fit : H≤2*n) (dp : 0≤d)
    (poor : (H:ℝ)*rowPrimes n≤((starts n H).card:ℝ)*(μ-d)) :
    ((starts n H).card:ℝ)*d^2≤localEnergy n H μ := by
  let A := starts n H
  have cap : ∑a∈A,(shortCount a H:ℝ)≤(H:ℝ)*rowPrimes n := by exact_mod_cast incidences fit
  have diff : (A.card:ℝ)*d≤∑a∈A,(μ-(shortCount a H:ℝ)) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    change (H:ℝ)*rowPrimes n≤(A.card:ℝ)*(μ-d) at poor
    linarith only [cap,poor]
  have cauchy := sq_sum_le_card_mul_sum_sq (s:=A) (f:=fun a => μ-(shortCount a H:ℝ))
  have ap : 0<(A.card:ℝ) := by
    apply Nat.cast_pos.mpr; rw [starts_card fit]; omega
  have sq := pow_le_pow_left₀ (mul_nonneg ap.le dp) diff 2
  apply le_of_mul_le_mul_left (a:=(A.card:ℝ)) _ ap
  change (A.card:ℝ)*(A.card*d^2)≤(A.card:ℝ)*∑a∈A,(μ-(shortCount a H:ℝ))^2
  nlinarith only [sq,cauchy]

private theorem sum_energy {N K H : ℕ} (μ : ℝ) :
    (∑i∈range K,localEnergy (N+i) H μ)≤blockEnergy N K H μ := by
  induction K with
  | zero => simp [blockEnergy]
  | succ k ih =>
    let m := N+k
    let f (a : ℕ) := (μ-(shortCount a H:ℝ))^2
    have sub : starts m H⊆Ico (m^2) ((m+1)^2) := by
      intro a ha
      obtain ⟨l,u⟩ := mem_Icc.mp ha
      exact mem_Ico.mpr ⟨l,(u.trans (Nat.sub_le ..)).trans_lt (by nlinarith)⟩
    have localBound : localEnergy m H μ≤∑a∈Ico (m^2) ((m+1)^2),f a :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    have join := sum_Ico_consecutive f (Nat.pow_le_pow_left (Nat.le_add_right N k) 2)
      (Nat.pow_le_pow_left (Nat.le_succ m) 2)
    rw [sum_range_succ]
    exact (add_le_add ih localBound).trans_eq join

/-- Upper bound for the number of rows whose prime count is at most B,
using only the sliding prime-count variance over one contiguous block. -/
theorem exceptional_rows {N K H : ℕ} {μ d B : ℝ} (fit : H≤2*N) (dp : 0≤d) (below : d≤μ)
    (threshold : (H:ℝ)*B≤(2*N+1-H:ℕ)*(μ-d)) :
    let E := (range K).filter (fun i => (rowPrimes (N+i):ℝ)≤B)
    (E.card:ℝ)*(2*N+1-H:ℕ)*d^2≤blockEnergy N K H μ := by
  intro E
  let M := 2*N+1-H
  have one (i : ℕ) (hi : i∈E) : (M:ℝ)*d^2≤localEnergy (N+i) H μ := by
    have fits : H≤2*(N+i) := by omega
    have ge : (M:ℝ)≤(starts (N+i) H).card := by
      apply Nat.cast_le.mpr; rw [starts_card fits]; dsimp [M]; omega
    exact (mul_le_mul_of_nonneg_right ge (sq_nonneg d)).trans (poor_row_energy fits dp
      (((mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 (Nat.cast_nonneg H)).trans threshold).trans
        (mul_le_mul_of_nonneg_right ge (sub_nonneg.mpr below))))
  have s := sum_le_sum one
  rw [sum_const,nsmul_eq_mul] at s
  have sub := sum_le_sum_of_subset_of_nonneg (f:=fun i => localEnergy (N+i) H μ)
    (show E⊆range K from filter_subset ..) (fun _ _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  change (E.card:ℝ)*M*d^2≤_
  rw [mul_assoc]
  exact (s.trans sub).trans (sum_energy μ)

/-- A budget below the cost of one exceptional row excludes all such rows. -/
theorem all_above_of_energy {N K H : ℕ} {μ d B : ℝ} (fit : H≤2*N) (dp : 0≤d) (below : d≤μ)
    (threshold : (H:ℝ)*B≤(2*N+1-H:ℕ)*(μ-d)) (budget : blockEnergy N K H μ<(2*N+1-H:ℕ)*d^2) :
    ∀ i∈range K, B<(rowPrimes (N+i):ℝ) := by
  intro i hi
  by_contra! bad
  let E := (range K).filter (fun j => (rowPrimes (N+j):ℝ)≤B)
  have emem : i∈E := mem_filter.mpr ⟨hi,bad⟩
  have one : (1:ℝ)≤E.card := by exact_mod_cast (show 1≤E.card from card_pos.mpr ⟨i,emem⟩)
  have lower := exceptional_rows (K:=K) fit dp below threshold
  change (E.card:ℝ)*(2*N+1-H:ℕ)*d^2≤_ at lower
  have non : 0≤((2*N+1-H:ℕ):ℝ)*d^2 := by positivity
  have c := mul_le_mul_of_nonneg_right one non
  linarith only [lower,budget,c]

theorem all_rows_of_energy {N K H : ℕ} {μ : ℝ} (fit : H≤2*N) (mp : 0≤μ)
    (budget : blockEnergy N K H μ<(2*N+1-H:ℕ)*μ^2) :
    ∀ i∈range K, 0<rowPrimes (N+i) := by
  intro i hi
  exact_mod_cast all_above_of_energy (B:=0) fit mp le_rfl (by simp) budget i hi

/-- The real-valued maximum of H²(L-H) occurs at 2L/3. -/
theorem window_max {L H : ℝ} (l : 0≤L) (h : 0≤H) :
    27*H^2*(L-H)≤4*L^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (2*L-3*H)) (show 0≤L+3*H by linarith)]

/-- The rounded window length yields an explicit sufficient local
second-moment budget, uniformly in the number of rows in the block. -/
theorem log_energy_certificate {N K : ℕ} (hn : 2≤N) :
    let H := N+N/3+1
    let μ := (H:ℝ)/(2*Real.log N)
    blockEnergy N K H μ<8*(N:ℝ)^3/(27*(Real.log N)^2) →
      ∀ i∈range K, 0<rowPrimes (N+i) := by
  intro H μ budget
  have fit : H≤2*N := by dsimp [H]; omega
  have hlow : 4*(N:ℝ)≤3*H := by exact_mod_cast (show 4*N≤3*H by dsimp [H]; omega)
  have mlow : 2*(N:ℝ)≤3*(2*N+1-H:ℕ) := by
    exact_mod_cast (show 2*N≤3*(2*N+1-H) by dsimp [H]; omega)
  have lp := Real.log_pos (show 1<(N:ℝ) by exact_mod_cast (show 1<N by omega))
  apply all_rows_of_energy fit (show 0≤μ by dsimp [μ]; positivity)
  apply budget.trans_le
  dsimp only [μ]
  field_simp [lp.ne']
  have square := pow_le_pow_left₀ (show 0≤4*(N:ℝ) by positivity) hlow 2
  have first := mul_le_mul_of_nonneg_left square (show 0≤2*(N:ℝ) by positivity)
  have second := mul_le_mul_of_nonneg_right mlow (sq_nonneg (3*(H:ℝ)))
  nlinarith only [first,second]

#print axioms log_energy_certificate
#print axioms exceptional_rows
end LocalLegendre.BlockTrace
