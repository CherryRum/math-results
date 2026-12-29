import RunNamiHalf
noncomputable section
namespace LocalLegendre.RunNami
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

variable {u v z : ℝ} {q j : ℕ}

variable {J K : ℕ} {a b : ℝ} {P Q : ℕ → ℝ}

def Segment (r J K : ℕ) := r^2 ≤ J ∧ J ≤ K ∧ K < (r+1)^2
def weighted (r J K : ℕ) := (∑ n ∈ Ioc J K, wt n) - (cut K-cut J)*r

theorem midpoints (d : 0 < r) (v : Segment r J K) :
    (r:ℝ)^2 ≤ half J ∧ half J ≤ half K ∧ half K ≤ ((r+1:ℕ):ℝ)^2 ∧ 0 ≤ cut J := by
  have p : (1:ℝ) ≤ (r:ℝ)^2 := by exact_mod_cast Nat.one_le_pow 2 r d
  have y : (r:ℝ)^2 ≤ J := by exact_mod_cast v.1
  have z : (J:ℝ) ≤ K := by exact_mod_cast v.2.1
  have f : (K:ℝ)+1 ≤ ((r+1:ℕ):ℝ)^2 := by exact_mod_cast v.2.2
  unfold cut half
  exact ⟨by linarith,by linarith,by linarith,log_nonneg (by linarith)⟩

theorem frame (p : 0 < N) (l : N ≤ r) (y : r < 2*N) (v : Segment r J K) :
    inside N r (cut J) (cut K) := by
  have h := p.trans_le l
  obtain ⟨s,t,u,_⟩ := midpoints h v
  have a := log_le_log (by positivity) s
  have b := log_le_log (half_pos K) u
  rw [log_pow,Nat.cast_ofNat] at a b
  have z : K < (2*N+4)^2 := v.2.2.trans_le (Nat.pow_le_pow_left (by omega) 2)
  exact ⟨a,log_le_log (half_pos J) t,b,fun n e =>
    ⟨separated_cut p (v.2.1.trans_lt z) e,separated_cut p z e⟩⟩

theorem identify (p : 0 < r) (y : r < 2*N) (v : Segment r J K) :
    estimate N r (cut J) (cut K) = weighted r J K := by
  have z : K < (2*N+4)^2 := v.2.2.trans_le (Nat.pow_le_pow_left (by omega) 2)
  have h : (atoms N).filter (fun n => cut J < angle n ∧ angle n ≤ cut K) = Ioc J K := by
    ext n
    rw [mem_filter,atoms,mem_range,mem_Ioc]
    by_cases e : n = 0
    · subst n
      have w := (midpoints p v).2.2.2
      simp [angle,not_lt.mpr w]
    have i : (0:ℝ) < n := by positivity
    rw [cut,cut,angle,log_lt_log_iff (half_pos J) i,log_le_log_iff i (half_pos K)]
    have a : half J < n ↔ J < n := by
      constructor
      · intro d
        by_contra! t
        unfold half at d
        linarith only [d,Nat.cast_le (α:=ℝ) |>.mpr t]
      intro t
      have w : (J:ℝ)+1 ≤ n := by exact_mod_cast t
      unfold half;linarith
    have b : (n:ℝ) ≤ half K ↔ n ≤ K := by
      constructor
      · intro d
        by_contra! t
        have w : (K:ℝ)+1 ≤ n := by exact_mod_cast t
        unfold half at d;linarith
      intro t
      unfold half;linarith only [Nat.cast_le (α:=ℝ) |>.mpr t]
    rw [a,b]
    omega
  rw [estimate,RunKaze.weight,← sum_filter,h,weighted]

theorem integer_bound (hr : RealWeil) :
    ∀ᶠ N : ℕ in atTop, ∀ J K : ℕ → ℕ, (∀ i ∈ Ico N (2*N), Segment i (J i) (K i)) →
      ∑ i ∈ Ico N (2*N), (weighted i (J i) (K i))^2 ≤ 102400*(log N)^4 := by
  filter_upwards [sharp hr,eventually_gt_atTop 0] with N h p J K f
  refine le_trans ?_ (h (fun i => cut (J i)) (fun i => cut (K i))
    (fun i e => frame p (mem_Ico.mp e).1 (mem_Ico.mp e).2 (f i e)))
  exact le_of_eq (sum_congr rfl fun i e => congrArg (·^2)
    (identify (p.trans_le (mem_Ico.mp e).1) (mem_Ico.mp e).2 (f i e)).symm)

#print axioms midpoints
#print axioms frame
#print axioms identify
#print axioms integer_bound
end LocalLegendre.RunNami
