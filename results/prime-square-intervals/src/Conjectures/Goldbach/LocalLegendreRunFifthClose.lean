import Conjectures.Goldbach.LocalLegendreRunFifthGeometry

/-! Subdivide every occupied height cell and subtract the diagonal before counting genuine pairs. -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped ArithmeticFunction.Moebius Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

open Pairs (count index cell step height)

def degree (Z : Finset ℂ) (h : ℝ) (z : ℂ) : ℝ :=
  ((Z.filter fun w => w ≠ z ∧ |w.im-z.im| < h).card:ℝ)

def closePairs (Z : Finset ℂ) (h : ℝ) := ∑ z ∈ Z, degree Z h z

theorem local_pairs {Z U : Finset ℂ} (s : U ⊆ Z) {L : ℕ} {h u : ℝ}
    (p : 0 < h) (q : ∀ z ∈ U, u ≤ z.im ∧ z.im < u+L*h) :
    (U.card:ℝ)^2 ≤ L*((∑ z ∈ U, degree Z h z)+(U.card:ℝ)) := by
  let g (z : ℂ) := ⌊(z.im-u)/h⌋₊
  let F (i : ℕ) := U.filter fun z => g z = i
  have loc (z : ℂ) (i : z ∈ U) : (g z:ℝ)*h ≤ z.im-u ∧ z.im-u < ((g z:ℝ)+1)*h := by
    exact ⟨(le_div_iff₀ p).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (q z i).1) p.le)),
      (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)⟩
  have hit (z : ℂ) (i : z ∈ U) : g z ∈ range L := by
    rw [mem_range]
    have a : (g z:ℝ)*h < (L:ℝ)*h := by linarith only [(loc z i).1,(q z i).2]
    exact_mod_cast (lt_of_mul_lt_mul_right a p.le)
  have total : ∑ i ∈ range L,((F i).card:ℝ) = U.card := by
    simpa [F] using (sum_fiberwise_of_maps_to (s:=U) (t:=range L) hit (fun _ => (1:ℝ)))
  have r := sq_sum_le_card_mul_sum_sq (s:=range L) (f:=fun i => ((F i).card:ℝ))
  rw [total,card_range] at r
  apply r.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have identity : ∑ i ∈ range L, ((F i).card:ℝ)^2 = ∑ z ∈ U, ((F (g z)).card:ℝ) := by
    rw [←sum_fiberwise_of_maps_to (s:=U) (t:=range L) hit (fun z => ((F (g z)).card:ℝ))]
    apply sum_congr rfl
    intro i _
    have c : ((F i).card:ℝ)^2 = ∑ _z ∈ F i, ((F i).card:ℝ) := by simp [sq]
    rw [c]
    apply sum_congr rfl
    intro z hz
    rw [(mem_filter.mp hz).2]
  have ones : (U.card:ℝ) = ∑ _z ∈ U, (1:ℝ) := by simp
  rw [identity,ones,←sum_add_distrib]
  apply sum_le_sum
  intro z i
  let D := Z.filter fun w => w ≠ z ∧ |w.im-z.im| < h
  have sub : F (g z) ⊆ insert z D := by
    intro w e
    obtain ⟨j,t⟩ := mem_filter.mp e
    rcases eq_or_ne w z with a|a
    · exact mem_insert.mpr (Or.inl a)
    have b := loc w j
    rw [t] at b
    have c := loc z i
    exact mem_insert.mpr (Or.inr (mem_filter.mpr
      ⟨s j,a,abs_lt.mpr ⟨by linarith only [b.1,c.2],by linarith only [b.2,c.1]⟩⟩))
  change ((F (g z)).card:ℝ) ≤ (D.card:ℝ)+1
  exact_mod_cast (card_le_card sub).trans (card_insert_le z D)

theorem dense_pairs {Z : Finset ℂ} {N : ℝ} {T M : ℕ} {σ : ℝ} {A : ℕ → ℂ}
    (q : Packet N Z T M σ A) (d : packed N Z) (L : ℕ) (l : 1 ≤ L) :
    N^(381/1000:ℝ)*Z.card ≤ L*(closePairs Z ((step N:ℝ)/L)+(Z.card:ℝ)) := by
  have pl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L from l)
  let H := (step N:ℝ)/L
  have ph : 0 < H := div_pos (Pairs.step_pos N) pl
  have pos (z : ℂ) (i : z ∈ Z) : 0 ≤ z.im :=
    (Nat.cast_nonneg _).trans (q.zeros z i).2.2.2.1
  have hit (z : ℂ) (i : z ∈ Z) : index N z ∈ range (count N) := by
    apply Pairs.inside N
    rw [abs_of_nonneg (pos z i)]
    exact (q.zeros z i).2.2.2.2.2
  have a (j : ℕ) : N^(381/1000:ℝ)*((cell N Z j).card:ℝ) ≤
      L*((∑ z ∈ cell N Z j,degree Z H z)+((cell N Z j).card:ℝ)) := by
    rcases (cell N Z j).eq_empty_or_nonempty with b|b
    · simp [b]
    apply le_trans (mul_le_mul_of_nonneg_right (d j b).1.le (Nat.cast_nonneg _))
    rw [←sq]
    apply local_pairs (filter_subset ..) (u:=RunTandem.edge (step N) j) ph
    intro z i
    have v := Pairs.in_cell N z
    rw [(mem_filter.mp i).2,abs_of_nonneg (pos z (mem_filter.mp i).1),RunTandem.edge_step] at v
    unfold H
    rw [mul_div_cancel₀ _ pl.ne']
    exact v
  have b := sum_le_sum (s:=range (count N)) (fun j _ => a j)
  have total : ∑ i ∈ range (count N), ((cell N Z i).card:ℝ) = Z.card := by
    simpa [cell] using (sum_fiberwise_of_maps_to (s:=Z) (t:=range (count N)) hit (fun _ => (1:ℝ)))
  have eq : ∑ i ∈ range (count N),∑ z ∈ cell N Z i, degree Z H z = closePairs Z H :=
    sum_fiberwise_of_maps_to hit (degree Z H)
  rw [←mul_sum,←mul_sum,sum_add_distrib,eq,total] at b
  exact b

theorem many_pairs {Z : Finset ℂ} {N : ℝ} {T M : ℕ} {σ : ℝ} {A : ℕ → ℂ}
    (q : Packet N Z T M σ A) (d : packed N Z) (s : N^(5925/10000:ℝ) < Z.card)
    (n : 2 ≤ N^(1/1000:ℝ)) (L : ℕ) (l : 1 ≤ L) (r : (L:ℝ) ≤ N^(38/100:ℝ)) :
    N^(9735/10000:ℝ) < 2*L*closePairs Z ((step N:ℝ)/L) := by
  have np := zero_lt_one.trans_le q.scales.base
  have b : 2*(L:ℝ) ≤ N^(381/1000:ℝ) := by
    apply (mul_le_mul n r (Nat.cast_nonneg _) (by positivity)).trans_eq
    rw [←Real.rpow_add np]
    norm_num
  have a := mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) Z.card)
  have t := mul_lt_mul_of_pos_left s (by positivity : 0 < N^(381/1000:ℝ))
  rw [←Real.rpow_add np,show (381/1000:ℝ)+5925/10000=9735/10000 by norm_num] at t
  linarith only [t,a,dense_pairs q d L l]

#print axioms local_pairs
#print axioms dense_pairs
#print axioms many_pairs
end LocalLegendre.RunFifth
