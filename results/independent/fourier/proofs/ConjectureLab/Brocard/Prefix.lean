module

public import ConjectureLab.Brocard.Phase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A monotone multiplier converts a weighted lower bound into a large
ordinary partial sum of cosines. Multiplicities are stored separately. -/

@[expose] public section
namespace ConjectureLab.Brocard.Prefix
open Real Finset Phase
open scoped Classical
noncomputable section

/-- Finite Abel summation, with no sign restrictions on the summands. -/
theorem abel (s : Finset ℝ) (f : ℝ → ℝ) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ t ∈ s, ∑ x ∈ s with x ≤ t, f x ≤ M)
    (w : ℝ → ℝ) (B : ℝ) (hb : 0 ≤ B) (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ B)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → w y ≤ w x) :
    ∑ x ∈ s, w x * f x ≤ B*M := by
  induction s using Finset.induction_on_max generalizing w B with
  | empty => simpa using mul_nonneg hb hm
  | insert a s ha ih =>
    have hnot : a ∉ s := fun h' => (ha _ h').false
    have hmax : ∑ x ∈ insert a s, f x ≤ M := by
      have ht := h a (mem_insert_self _ _)
      rwa [filter_true_of_mem (fun x hx => by
        rcases mem_insert.mp hx with rfl|hx
        · exact le_rfl
        · exact (ha x hx).le)] at ht
    have hh : ∀ t ∈ s, ∑ x ∈ s with x ≤ t, f x ≤ M := by
      intro t ht
      have hs := h t (mem_insert_of_mem ht)
      simpa [filter_insert,not_le.mpr (ha _ ht)] using hs
    have hva := hw a (mem_insert_self _ _)
    have hsub : ∑ x ∈ s, (w x - w a)*f x ≤ (B-w a)*M := by
      apply ih hh (fun x => w x - w a) _ (sub_nonneg.mpr hva.2)
      · intro x hx
        have hg := hd x (mem_insert_of_mem hx) a (mem_insert_self _ _) (ha _ hx).le
        exact ⟨sub_nonneg.mpr hg,sub_le_sub (hw x (mem_insert_of_mem hx)).2 le_rfl⟩
      · intro x hx y hy hxy
        exact sub_le_sub (hd x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy) le_rfl
    have htop := mul_le_mul_of_nonneg_left hmax hva.1
    rw [sum_insert hnot,mul_add,mul_sum] at htop
    simp only [sub_mul,sum_sub_distrib] at hsub
    rw [sum_insert hnot]
    linarith

def kernel (s : ℝ) : ℝ := 1 - (s - sin s)/(2*π)

theorem decreasing : Antitone kernel := by
  intro x y h
  have ht := (le_abs_self _).trans (abs_sin_sub_sin_le y x)
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at ht
  unfold kernel
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right (by linarith) (by positivity))

def term (p : ℕ) (μ : ℝ → ℕ) (t : ℝ) : ℝ :=
  μ t * cos (t*log ((p:ℝ)*(p+2)))

def Input (p : ℕ) (s : Finset ℝ) (μ : ℝ → ℕ) : Prop :=
  (∀ t ∈ s, 0 < t ∧ step p * t ≤ 2*π) ∧
  2 - 360*(log p)^2/p ≤ 2*step p * (∑ t ∈ s, kernel (step p*t)*term p μ t) +
    2*log p / p * primeCount (p^2) ((p+2)^2)

theorem large {p q : ℕ} (hp : 70500000000000 ≤ p) (hg : p+2 ≤ q)
    (hc : primeCount (p^2) (q^2) < 4)
    {s : Finset ℝ} {μ : ℝ → ℕ} (H : Input p s μ) :
    ∃ t ∈ s, t ≤ π*(p+2) ∧ 0.49999999*p < ∑ x ∈ s with x ≤ t, term p μ x := by
  have hx : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hl := Fourier.logs hp
  have hs : 2 / ((p:ℝ)+2) ≤ step p := by
    unfold step
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    rw [inv_div]
    field_simp
    linarith
  have hstep : 0 < step p := lt_of_lt_of_le (by positivity) hs
  have hu : step p ≤ 2 / p := by
    unfold step
    refine le_trans (log_le_sub_one_of_pos (by positivity)) ?_
    field_simp
    linarith
  by_contra! h
  have hm : ∀ t ∈ s, ∑ x ∈ s with x ≤ t, term p μ x ≤ 0.49999999*p := by
    intro t ht
    apply h t ht
    have h' := (mul_le_mul_of_nonneg_right hs (H.1 t ht).1.le).trans (H.1 t ht).2
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < p+2)] at h'
    linarith
  have hsum : ∑ t ∈ s, kernel (step p*t)*term p μ t ≤ 1*(0.49999999*p) := by
    apply abel s (term p μ) (by positivity) hm (fun t => kernel (step p*t)) 1 (by norm_num)
    · intro t ht
      obtain ⟨ht',ht''⟩ := H.1 t ht
      constructor
      · refine le_trans ?_ (decreasing ht'')
        simp [kernel,pi_ne_zero]
      · refine (decreasing (show 0 ≤ step p*t by positivity)).trans ?_
        simp [kernel]
    · exact fun _ _ _ _ hxy => decreasing (mul_le_mul_of_nonneg_left hxy hstep.le)
  have hscore := (mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*step p by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  have hz : 2*step p * (∑ t ∈ s, kernel (step p*t)*term p μ t) ≤ 1.99999996 := by
    refine hscore.trans ?_
    field_simp
    norm_num
  have hh := primeCount_mono (a := p^2) le_rfl (Nat.pow_le_pow_left hg 2)
  have hn : (primeCount (p^2) ((p+2)^2):ℝ) ≤ 3 :=
    by exact_mod_cast (show primeCount (p^2) ((p+2)^2) ≤ 3 by omega)
  have hb : 2*log p / p * primeCount (p^2) ((p+2)^2) ≤ (log p)^2 / p := by
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ log (p:ℝ) by linarith) (sub_nonneg.mpr hn)]
  have hi := H.2
  rw [mul_div_assoc] at hi
  linarith [Phase.size hp]

end
end ConjectureLab.Brocard.Prefix
