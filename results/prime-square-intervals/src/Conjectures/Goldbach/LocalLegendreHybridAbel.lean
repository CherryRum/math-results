module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-! Ordered summation without sorting. Equal coordinates are removed
as a group. The second application uses a logarithmic potential. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace LocalLegendre.Hybrid
set_option maxHeartbeats 600000

variable {ι : Type*}

theorem partial_sum (h : ι → ℝ) (f : ι → ℂ) (g : ℝ → ℂ) (V : ℝ → ℝ)
    (S : Finset ι) {a b : ℝ} (hab : a≤b) (mon : MonotoneOn V (Set.Icc a b))
    (bounds : ∀ i ∈ S, h i ∈ Set.Icc a b)
    (step : ∀ r s : ℝ, a≤r → r≤s → s≤b →
      ‖(g s - g r) * ∑ i ∈ S with s≤h i, f i‖ ≤ V s - V r) :
    ‖∑ i ∈ S, (g (h i)-g a)*f i‖ ≤ V b - V a := by
  -- Start the induction at a variable lower edge. Only strict shifts
  -- need a tail bound, which permits ties at the released edge.
  suffices H : ∀ U : Finset ι, ∀ x : ℝ, x ∈ Set.Icc a b → U ⊆ S →
      (∀ i ∈ U, x ≤ h i) → (∀ i ∈ S, x < h i → i ∈ U) →
      ‖∑ i ∈ U, (g (h i)-g x)*f i‖ ≤ V b - V x by
    exact H S a ⟨le_rfl,hab⟩ (Subset.refl _) (fun i hi => (bounds i hi).1) (fun _ hi _ => hi)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro x hx sub low all
    rcases U.eq_empty_or_nonempty with rfl|ne
    · rw [sum_empty,norm_zero]
      exact sub_nonneg.mpr (mon hx ⟨hab,le_rfl⟩ hx.2)
    obtain ⟨j,hj,m⟩ := exists_min_image U h ne
    have y := bounds j (sub hj)
    let W := U.filter (fun i => h j<h i)
    have w : W ⊂ U := ⟨filter_subset ..,fun q => lt_irrefl _ (mem_filter.mp (q hj)).2⟩
    have recu := ih W w (h j) y (w.1.trans sub)
      (fun i hi => (mem_filter.mp hi).2.le) (fun i hi lt =>
        mem_filter.mpr ⟨all i hi ((low j hj).trans_lt lt),lt⟩)
    have jump : ‖(g (h j)-g x)*∑ i ∈ U, f i‖ ≤ V (h j)-V x := by
      rcases (low j hj).eq_or_lt with eq|lt
      · simp [eq]
      have eq : S.filter (fun i => h j≤h i) = U := by
        ext i
        exact ⟨fun p => all i (mem_filter.mp p).1 (lt.trans_le (mem_filter.mp p).2),
          fun p => mem_filter.mpr ⟨sub p,m i p⟩⟩
      simpa only [eq] using step x (h j) hx.1 lt.le y.2
    have same : (∑ i ∈ W, (g (h i)-g (h j))*f i) =
        ∑ i ∈ U, (g (h i)-g (h j))*f i := by
      apply sum_subset w.1
      intro i hi nw
      have eq := (m i hi).eq_or_lt.resolve_right (fun p => nw (mem_filter.mpr ⟨hi,p⟩))
      rw [eq,sub_self,zero_mul]
    have split : (∑ i ∈ U, (g (h i)-g x)*f i) =
        (∑ i ∈ W, (g (h i)-g (h j))*f i) + (g (h j)-g x)*∑ i ∈ U, f i := by
      rw [same,mul_sum,←sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by ring)
    rw [split]
    exact (norm_add_le ..).trans ((add_le_add recu jump).trans_eq (by ring))

def spin (t : ℝ) : ℂ := Complex.exp (↑t*Complex.I)

theorem spin_norm (t : ℝ) : ‖spin t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem spin_add (s t : ℝ) : spin (s+t)=spin s*spin t := by
  unfold spin
  rw [←Complex.exp_add,Complex.ofReal_add,add_mul]

theorem spin_dist (s t : ℝ) : ‖spin s-spin t‖ ≤ |s-t| := by
  have eq : spin s-spin t=(spin (s-t)-1)*spin t := by
    rw [sub_mul,one_mul,←spin_add,sub_add_cancel]
  rw [eq,norm_mul,spin_norm,mul_one,spin,mul_comm]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x:=s-t)

theorem phase_tails (h : ι → ℝ) (f : ι → ℂ) (S : Finset ι) {B k K : ℝ}
    (bp : 0≤B) (kp : 0≤k) (cp : 0≤K)
    (bound : ∀ i ∈ S, |h i|≤B)
    (test : ∀ s : ℝ, ‖∑ i ∈ S with s≤h i, f i‖ ≤ K) :
    ‖∑ i ∈ S, spin (h i*k)*f i‖ ≤ (1+2*B*k)*K := by
  have g := partial_sum h f (fun t => spin (t*k)) (fun t => t*k*K)
    S (show -B≤B by linarith) (fun _ _ _ _ h => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h kp) cp)
    (fun i hi => abs_le.mp (bound i hi)) (by
      intro r s _ rs _
      rw [norm_mul]
      apply (mul_le_mul (spin_dist ..) (test s) (norm_nonneg _) (abs_nonneg _)).trans
      rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_right rs kp))]
      exact le_of_eq (by ring))
  have t := test (-B)
  rw [filter_true_of_mem (fun i hi => (abs_le.mp (bound i hi)).1)] at t
  simp only [sub_mul,sum_sub_distrib,←mul_sum] at g
  have b := norm_add_le ((∑ i ∈ S,spin (h i*k)*f i)-spin (-B*k)*∑ i ∈ S,f i)
    (spin (-B*k)*∑ i ∈ S,f i)
  rw [sub_add_cancel,norm_mul,spin_norm,one_mul] at b
  linarith only [g,t,b]

theorem weight_tails (h : ι → ℝ) (f : ι → ℂ) (S : Finset ι) {a K : ℝ}
    (ap : 0<a) (au : a≤1) (cp : 0≤K)
    (bound : ∀ i ∈ S, h i ∈ Set.Icc a 1)
    (test : ∀ s : ℝ, a≤s → s≤1 → s*‖∑ i ∈ S with s≤h i, f i‖ ≤ K) :
    ‖∑ i ∈ S, (h i:ℂ)*f i‖ ≤ (1-log a)*K := by
  have g := partial_sum h f (fun t => ↑t) (fun t => log t*K)
    S au (fun x hx _ _ h => mul_le_mul_of_nonneg_right
      (Real.log_le_log (ap.trans_le hx.1) h) cp) bound (by
      intro r s hr rs hu
      have rp := ap.trans_le hr
      have sp := rp.trans_le rs
      rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr rs)]
      have u : (s-r)/s ≤ log s-log r := by
        have hh := Real.log_le_sub_one_of_pos (div_pos rp sp)
        rw [Real.log_div rp.ne' sp.ne'] at hh
        rw [sub_div,div_self sp.ne']
        linarith
      apply le_trans _ ((mul_le_mul_of_nonneg_right u cp).trans_eq
        (show (log s-log r)*K=log s*K-log r*K by ring))
      rw [div_mul_eq_mul_div,le_div_iff₀ sp,mul_assoc,mul_comm _ s]
      exact mul_le_mul_of_nonneg_left (test s (hr.trans rs) hu) (sub_nonneg.mpr rs))
  have t := test a le_rfl au
  rw [filter_true_of_mem (fun i hi => (bound i hi).1)] at t
  simp only [sub_mul,sum_sub_distrib,←mul_sum,log_one,zero_mul] at g
  have b := norm_add_le ((∑ i ∈ S,(h i:ℂ)*f i)-(a:ℂ)*∑ i ∈ S,f i)
    ((a:ℂ)*∑ i ∈ S,f i)
  rw [sub_add_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap] at b
  linarith only [g,t,b]

#print axioms partial_sum
#print axioms phase_tails
#print axioms weight_tails
end LocalLegendre.Hybrid
