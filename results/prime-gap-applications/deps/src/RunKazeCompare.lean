import RunKazeEdges
noncomputable section
namespace LocalLegendre.RunKaze
open Finset Real Filter MeasureTheory
open scoped Classical Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {N k j i n : ℕ} {a b r A B x y z u v h C D M : ℝ}
variable {φ ψ f g : ℝ → ℝ} {S : Finset ℕ} {p w : ℕ → ℝ}

theorem near (s : Shape ψ h) (c : Continuous f) (m : 0 ≤ M) (d : Close f a b h r M)
    (l : a ≤ b) : |average ψ h f a b - ∫ t in a..b, f t| ≤ 2*M*h := by
  let I := Set.Ioc (-h) h
  let F (v : ℝ) := ∫ t in a-v..b-v, f t
  let J := ∫ t in a..b, f t
  have j (k : ℝ) : (∫ v in I, ψ v*k) = k := by rw [integral_mul_const,s.area,one_mul]
  have y : Continuous F := sliding c a b
  have i : IntegrableOn (fun v => ψ v * F v) I volume :=
    (s.cont.mul y).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have g (k : ℝ) : IntegrableOn (fun v => ψ v*k) I volume :=
    (s.cont.mul continuous_const).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have u : |(∫ v in I, ψ v * F v) - J| ≤ 2*M*h := by
    rw [← j J,← integral_sub i (g J)]
    refine abs_integral_le_integral_abs.trans ?_
    refine le_trans ?_ (j (2*M*h)).le
    apply integral_mono_ae (i.sub (g J)).abs (g _)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=-h) (b:=h))] with v e
    have w : |v| ≤ h := abs_le.mpr ⟨e.1.le,e.2⟩
    change |ψ v*F v-ψ v*J| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg (s.nonneg v)]
    exact mul_le_mul_of_nonneg_left (translate_bound c m d w l) (s.nonneg v)
  exact u

theorem difference (s : Shape φ A) (t : Shape ψ B) (l : a ≤ b)
    (u : 0 ≤ C) (v : 0 ≤ D)
    (d : Close (smooth S p w φ) a b B r C) (e : Close (smooth S p w ψ) a b A r D) :
    |(∫ z in a..b, smooth S p w φ z) - ∫ z in a..b, smooth S p w ψ z| ≤
      2*C*B+2*D*A := by
  have i := near t (smooth_cont s.cont S p w) u d l
  have j := near s (smooth_cont t.cont S p w) v e l
  rw [cross s t l S p w] at i
  obtain ⟨k,g⟩ := abs_le.mp i
  obtain ⟨h,f⟩ := abs_le.mp j
  rw [abs_le]
  constructor <;> linarith only [k,g,h,f]

#print axioms near
#print axioms difference
end LocalLegendre.RunKaze
