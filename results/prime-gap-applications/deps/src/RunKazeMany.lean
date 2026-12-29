import RunKazeDyadic
noncomputable section
namespace LocalLegendre.RunKaze
open Finset Real Filter MeasureTheory
open scoped Classical Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
variable {N k j i n : ℕ} {a b r A B x y z u v h C D M : ℝ}
variable {φ ψ f g : ℝ → ℝ} {S : Finset ℕ} {p w : ℕ → ℝ}

variable {F : ℕ → ℝ → ℝ} {H U V X Y R : ℕ → ℝ} {L : ℕ → ℕ → ℝ}
variable {J : Finset ℕ}

theorem choose_max (c : Continuous f) (l : a ≤ b) :
    ∃ t ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, |f x-r| ≤ |f t-r| :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr l) (c.sub continuous_const).abs.continuousOn

theorem total (d : ∀ n ∈ J, |Y n| ≤ 5*∑ i ∈ range (k+1), L i n)
    (p : ∀ i ≤ k, ∑ n ∈ J, (L i n)^2 ≤ C) :
    ∑ n ∈ J, (Y n)^2 ≤ 25*((k:ℝ)+1)^2*C := by
  have j (n) (e : n ∈ J) : (Y n)^2 ≤ 25*((k:ℝ)+1)*∑ i ∈ range (k+1), (L i n)^2 := by
    have u := pow_le_pow_left₀ (abs_nonneg _) (d n e) 2
    rw [sq_abs,mul_pow] at u
    have a := sq_sum_le_card_mul_sum_sq (s:=range (k+1)) (f:=fun i => L i n)
    rw [card_range,Nat.cast_add,Nat.cast_one] at a
    linarith only [u,a]
  refine (sum_le_sum j).trans ?_
  rw [← mul_sum,sum_comm]
  have u := sum_le_sum (s:=range (k+1)) (fun i e => p i (Nat.le_of_lt_succ (mem_range.mp e)))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at u
  linarith only [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 25*((k:ℝ)+1))]

theorem many (s : ∀ i ≤ k, Shape (F i) (H i))
    (t : ∀ i < k, H i = 2*H (i+1))
    (l : ∀ n ∈ J, U n ≤ V n) (e : ∀ n ∈ J, V n-U n ≤ 4*H 0)
    (g : ∀ n ∈ J, clear S p (U n) (V n) (H k))
    (cost : ∀ i ≤ k, ∀ x : ℕ → ℝ,
      (∀ n ∈ J, x n ∈ Set.Icc (U n-H 0) (V n+H 0)) →
      ∑ n ∈ J, (H i*|smooth S p w (F i) (x n)-R n|)^2 ≤ C) :
    ∑ n ∈ J, (weight S p w (U n) (V n)-(V n-U n)*R n)^2 ≤ 25*((k:ℝ)+1)^2*C := by
  have f (i) (a : i ≤ k) (n) (b : n ∈ J) :
      ∃ t ∈ Set.Icc (U n-H 0) (V n+H 0), ∀ x ∈ Set.Icc (U n-H 0) (V n+H 0),
        |smooth S p w (F i) x-R n| ≤ |smooth S p w (F i) t-R n| :=
    choose_max (smooth_cont (s i a).cont S p w) (by linarith only [l n b,(s 0 (by omega)).pos])
  choose! x d using f
  apply total (L:=fun i n => H i*|smooth S p w (F i) (x i n)-R n|)
  · intro n b
    exact dyadic s t (fun _ _ => abs_nonneg _) (fun i a => (d i a n b).2)
      (l n b) (e n b) (g n b)
  exact fun i a => cost i a (x i) (fun n b => (d i a n b).1)

#print axioms choose_max
#print axioms total
#print axioms many
end LocalLegendre.RunKaze
