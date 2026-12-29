import RunHodakaEdges
noncomputable section
namespace LocalLegendre.RunHodaka
open Finset Real Filter MeasureTheory
open scoped Classical Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {N k j i n : ℕ} {a b r A B x y z u v h C D M : ℝ}
variable {φ ψ f g : ℝ → ℝ} {S : Finset ℕ} {p w : ℕ → ℝ}

open RunKaze
variable {F : ℕ → ℝ → ℝ} {H R : ℕ → ℝ}

theorem telescope (s : ∀ i ≤ k, Shape (F i) (H i))
    (t : ∀ i < k, H i = 2*H (i+1)) (m : ∀ i ≤ k, 0 ≤ R i)
    (d : ∀ i ≤ k, Edges (smooth S p w (F i)) a b (2*H i) r (R i))
    (l : a ≤ b) (e : b-a ≤ H 0) (g : clear S p a b (H k)) :
    |weight S p w a b - (b-a)*r| ≤ 5*∑ i ∈ range (k+1), H i*R i := by
  let G := fun i => ∫ z in a..b, smooth S p w (F i) z
  let Y := fun i => H i*R i
  have p₀ := (s 0 (by omega)).pos
  have u₀ : Close (smooth S p w (F 0)) a b (H 0) r (R 0) := by
    intro z v
    apply (d 0 (by omega)).1
    constructor <;> linarith only [e,p₀,v.1,v.2]
  have init : |G 0-(b-a)*r| ≤ 4*Y 0 :=
    coarse (smooth_cont (s 0 (by omega)).cont S p w) (m 0 (by omega))
      u₀ p₀ l (by linarith only [e,p₀])
  have step (i) (y : i < k) : |G i-G (i+1)| ≤ Y i+4*Y (i+1) := by
    have v := RunHodaka.compare (s i y.le) (s (i+1) y) l (m i y.le) (m (i+1) y)
      (contract (d i y.le) (by linarith only [t i y,(s (i+1) y).pos] : H (i+1)≤2*H i))
      (contract (d (i+1) y) (t i y).le)
    refine v.trans ?_
    unfold Y
    rw [t i y]
    exact le_of_eq (by ring)
  have b' := accumulate init step
  have u : 0 ≤ Y k := mul_nonneg (s k le_rfl).pos.le (m k le_rfl)
  rw [← recover (s k le_rfl) l g w]
  exact (le_add_of_nonneg_right u).trans b'

#print axioms telescope
end LocalLegendre.RunHodaka
