import RunKitadakeGeometric
noncomputable section
namespace LocalLegendre.RunKitadake
open Finset Real Filter MeasureTheory
open scoped Classical Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {N k j i n : ℕ} {a b r A B x y z u v h C D M : ℝ}
variable {φ ψ f g : ℝ → ℝ} {S : Finset ℕ} {p w : ℕ → ℝ}

open RunKaze
variable {F : ℕ → ℝ → ℝ} {H R : ℕ → ℝ}

open RunHodaka (Edges)
variable {J : Finset ℕ} {L : ℕ → ℕ → ℝ} {U V Y Z : ℕ → ℝ}


def Around (U x : ℕ → ℝ) (J : Finset ℕ) (h : ℝ) :=
  ∀n∈J,x n∈Set.Icc (U n-2*h) (U n+2*h)

def cost (J S : Finset ℕ) (p w U R : ℕ → ℝ) (φ : ℝ → ℝ) (h C : ℝ) :=
  ∀x : ℕ → ℝ,Around U x J h →
    ∑n∈J,(h*|smooth S p w φ (x n)-R n|)^2≤C

theorem envelope (s : Shape φ h) (c : cost J S p w U R φ h C) :
    ∃Z : ℕ → ℝ,(∀n∈J,0≤Z n ∧ Close (smooth S p w φ) (U n) (U n) (2*h) (R n) (Z n)) ∧
      ∑n∈J,(h*Z n)^2≤C := by
  have j (n : ℕ) := choose_max (r:=R n) (smooth_cont s.cont S p w)
    (show U n-2*h≤U n+2*h by linarith only [s.pos])
  choose x a b using j
  exact ⟨_,fun n _ => ⟨abs_nonneg _,b n⟩,c x (fun n _ => a n)⟩

theorem many (s : ∀i≤ k,Shape (F i) (H i))
    (t : ∀i< k,H i=2*H (i+1)) (d : ∀i< k,Y i=2*Y (i+1))
    (l : ∀n∈J,U n≤V n) (e : ∀n∈J,V n-U n≤H 0)
    (g : ∀n∈J,clear S p (U n) (V n) (H k))
    (p₀ : ∀i≤ k,cost J S p w U R (F i) (H i) (Y i))
    (q₀ : ∀i≤ k,cost J S p w V R (F i) (H i) (Y i)) :
    ∑n∈J,(weight S p w (U n) (V n)-(V n-U n)*R n)^2≤600*Y 0 := by
  choose! A u a using fun i j => envelope (s i j) (p₀ i j)
  choose! B v b using fun i j => envelope (s i j) (q₀ i j)
  let M (i n : ℕ) := max (A i n) (B i n)
  have z (i) (h : i≤ k) (n) (j : n∈J) :
      Edges (smooth S p w (F i)) (U n) (V n) (2*H i) (R n) (M i n) := by
    exact ⟨fun _ m => le_max_of_le_left ((u i h n j).2 _ m),
      fun _ m => le_max_of_le_right ((v i h n j).2 _ m)⟩
  have r (i) (h : i≤ k) : ∑n∈J,(H i*M i n)^2≤2*Y i := by
    have y (n : ℕ) : (H i*M i n)^2≤(H i*A i n)^2+(H i*B i n)^2 := by
      unfold M
      rcases le_total (A i n) (B i n) with f|f
      · rw [max_eq_right f];exact le_add_of_nonneg_left (sq_nonneg _)
      rw [max_eq_left f];exact le_add_of_nonneg_right (sq_nonneg _)
    have x := sum_le_sum (s:=J) fun n _ => y n
    rw [sum_add_distrib] at x
    linarith only [a i h,b i h,x]
  rw [show 600*Y 0=300*(2*Y 0) by ring]
  refine RunKitadake.total (Y:=fun j => 2*Y j) (L:=fun i n => H i*M i n) (k:=k) ?_ r ?_
  · exact fun n j => RunHodaka.telescope s t
      (fun i h => le_max_of_le_left (u i h n j).1) (fun i h => z i h n j) (l n j) (e n j) (g n j)
  exact fun i h => congrArg (2*·) (d i h)

#print axioms envelope
#print axioms many
end LocalLegendre.RunKitadake
