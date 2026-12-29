import RunSoraCost
noncomputable section
namespace LocalLegendre.RunSora
open Finset Filter MeasureTheory PrimeGaps
open scoped Topology Classical ContDiff ComplexConjugate Real ArithmeticFunction
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
variable {m : ℝ → ℂ} {T D E c h : ℝ} {S : Finset ℕ} {b x : ℕ → ℝ}
open PrimeGaps.PositiveSide
variable {k : ℝ → ℂ}
open Wings Real
variable {r n H M N : ℕ} {δ ε : ℝ}
variable {B : ℝ}
variable {G : ℝ} {s : ℕ}
open RunClove RunThyme RunTulsi
variable (φ ψ : ContDiffBump (0:ℝ))
variable {U V : ℝ}
variable (F : ℕ → ContDiffBump (0:ℝ))
variable {L w : ℕ → ℝ}
variable {len : ℕ → ℕ}
variable {C : ℝ}

variable {A α : ℝ} {i : ℕ}

theorem minimum (a : 0 < α) (g : α ≤ 1/8) (p : 0 < N) (u : 0 < H)
    (d : (H:ℝ) ≤ α*N) (l : N ≤ r) (z : r+H ≤ 2*N) (m : poor α r H)
    (j : log (2*N:ℕ) ≤ (1+α)*log r) :
    2*α^3*H^2 ≤ spent N r H (ref N H α) (zoom N H α r) α := by
  have y : (N:ℝ) ≤ r := by exact_mod_cast l
  have x : (0:ℝ) < N := by positivity
  have v := x.trans_le y
  have q : 0 < ref N H α := by unfold ref;positivity
  have k := (adapted a g p u d l z).2
  have i := zero_lt_one.trans_le (fine a g p u l z).1
  have h := (loss a g p u d l z m j).trans (le_max_left _ 0)
  unfold spent
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) h 2) i k) (by positivity))
  unfold ref
  field_simp
  linarith only [y]

theorem log_band (a : 0 < α) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, N ≤ r → log (2*N:ℕ) ≤ (1+α)*log r := by
  filter_upwards [eventually_gt_atTop 0,(tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (log 2/α)] with N p t r l
  change log 2/α ≤ log N at t
  have u := log_le_log (by positivity : 0 < (N:ℝ)) (Nat.cast_le.mpr l)
  push_cast
  rw [log_mul (by norm_num) (by positivity)]
  linarith only [u,mul_le_mul_of_nonneg_left u a.le,(div_le_iff₀ a).mp t]

theorem deficient (hr : RealWeil) (a : 0 < α) (g : α ≤ 1/8) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, 0 < H → (H:ℝ) ≤ α*N →
      ∀ S : Finset ℕ, pack N (fun _ => H) S → (∀ r ∈ S, poor α r H) →
      S.card * α^3 * H^2 ≤ (log N)^2 := by
  filter_upwards [eventually_gt_atTop 0,log_band a,
    envelope hr (by positivity : 0 < 4/α) a] with N p j t H u d S y s
  have f : (H:ℝ) ≤ N := by
    linarith only [d,mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) N),
      Nat.cast_nonneg (α:=ℝ) N]
  have e := t S (fun _ => H) _ _ y (scale_fit a g p u (by exact_mod_cast f) y)
  have b (i) (w : i ∈ S) := minimum a g p u d (y.1 i w).1
    (y.1 i w).2.2 (s i w) (j i (y.1 i w).1)
  have k := (sum_le_sum b).trans e
  rw [sum_const,nsmul_eq_mul] at k
  have h : (1+2*α)^2 ≤ 2 := by nlinarith only [a,g]
  linarith only [k,mul_le_mul_of_nonneg_right h (sq_nonneg (log N))]

def rare (N : ℕ) (α : ℝ) := (Ico N (2*N)).filter fun r => poor α r 1

theorem rows (hr : RealWeil) (a : 0 < α) (g : α ≤ 1/8) :
    ∀ᶠ N : ℕ in atTop, (rare N α).card * α^3 ≤ (log N)^2 := by
  filter_upwards [deficient hr a g,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (1/α)] with N h t
  have l : pack N (fun _ => 1) (rare N α) := by
    constructor
    · intro r u
      obtain ⟨j,k⟩ := mem_Ico.mp (mem_filter.mp u).1
      exact ⟨j,Nat.one_pos,k⟩
    exact fun _ _ _ _ e => e
  have b : ((1:ℕ):ℝ) ≤ α*N := by
    rw [Nat.cast_one,mul_comm]
    exact (div_le_iff₀ a).mp t
  simpa using h 1 (by decide) b _ l (fun _ v => (mem_filter.mp v).2)

#print axioms minimum
#print axioms log_band
#print axioms deficient
#print axioms rows
end LocalLegendre.RunSora
