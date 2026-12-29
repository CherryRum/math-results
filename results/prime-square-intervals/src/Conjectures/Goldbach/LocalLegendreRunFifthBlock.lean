import Conjectures.Goldbach.LocalLegendreAmplifyRows
import Conjectures.Goldbach.LocalLegendreRunFifthWindow

/-! Count exceptional rows in a block of length floor (N^(1/5)). -/

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical ComplexConjugate
open AnalyticNumberTheory.PrimeDistribution AnalyticNumberTheory.AnalyticTools
  AnalyticNumberTheory.RiemannZeta AnalyticNumberTheory.DirichletSeries
  AnalyticNumberTheory.SieveMethods
open LocalLegendre.Amplify
namespace LocalLegendre.RunFifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

section
open LocalLegendre.Spectral LocalLegendre.SplitLine
open LocalLegendre.Locality (pos_e small_e)


open private charge_diff from Conjectures.Goldbach.LocalLegendreAmplifyCost

def span (N : ℕ) := ⌊(N:ℝ)^(1/5:ℝ)⌋₊
def costExp : ℝ := 1-80015/100000+Locality.e

theorem offset {N : ℝ} (hn : 1 < N) :
    shift (N^2) ((N+N^(1/5:ℝ))^2) ≤ 3/RunFifth.Pairs.width N := by
  have np : 0 < N := by linarith
  have wp := zero_lt_one.trans_le (span_one hn.le)
  have t : N^(1/5:ℝ)*RunFifth.Pairs.width N = N := by
    unfold RunFifth.Pairs.width
    rw [←Real.rpow_add np,show (1/5:ℝ)+800/1000 = 1 by norm_num,Real.rpow_one]
  have f : N^(1/5:ℝ) ≤ N := (Real.rpow_le_rpow_of_exponent_le hn.le
    (show (1/5:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  rw [shift,←Real.log_div (by positivity) (by positivity)]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  field_simp
  nlinarith only [congrArg (fun x => x*N) t,congrArg (fun x => x*N^(1/5:ℝ)) t,
    mul_le_mul_of_nonneg_right f np.le]

theorem local_charge (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, Thin N → chargeAt N Locality.e k ((N+N^(1/5:ℝ))^2) - chargeAt N Locality.e k (N^2)
      ≤ N*N^costExp := by
  have he := pos_e
  have h4 : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
  let D := (log 4 + 4)*6
  have hD : 0<D := by unfold D; positivity
  filter_upwards [local_energy,swallow (k*2) (C:=2) (by positivity) he,
    swallow k (C:=2*D) (by positivity) he,eventually_gt_atTop (1:ℝ)] with N hb hs hw hn thin
  specialize hb thin
  have np := zero_lt_one.trans hn
  have lp := Real.log_pos hn
  have xp : 0<N^2 := by positivity
  let y := (N+N^(1/5:ℝ))^2
  have f : N^(1/5:ℝ) ≤ N := (Real.rpow_le_rpow_of_exponent_le hn.le
    (show (1/5:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have yp : 0<y := by unfold y; positivity
  have hy : N^2≤y := by dsimp [y]; gcongr; exact le_add_of_nonneg_right (by positivity)
  have len : 0≤ shift (N^2) y := sub_nonneg.mpr (Real.log_le_log xp hy)
  have hc : Continuous (fun t => ‖mainWave N Locality.e t‖^2) := (mainWave_cont N Locality.e).norm.pow 2
  have hi := intervalIntegral.integral_mono_interval (μ := volume)
    (f:=fun t => ‖mainWave N Locality.e t‖^2) (le_refl (0:ℝ)) len (offset hn)
    (ae_of_all _ (fun t => sq_nonneg _)) (hc.intervalIntegrable ..)
  have hE : 2*(N^2*((log N)^k)^2 * (∫ t in (0:ℝ).. shift (N^2) y, ‖mainWave N Locality.e t‖^2)) ≤
      N*N^costExp := by
    have heq : N^2*N^Locality.e*N^(-(80015/100000:ℝ)) = N*N^costExp := by
      rw [←Real.rpow_two,←Real.rpow_add np,←Real.rpow_add np,
        show (2:ℝ)+Locality.e+ -(80015/100000:ℝ) = 1+costExp by unfold costExp; ring,
        Real.rpow_add np,Real.rpow_one]
    rw [pow_mul] at hs
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hi.trans hb)
      (by positivity : 0≤ N^2*((log N)^k)^2)) (by norm_num : (0:ℝ)≤2)).trans
    rw [←heq]
    linarith only [mul_le_mul_of_nonneg_right hs
      (by positivity : 0 ≤ N^2*N^(-(80015/100000:ℝ)))]
  have hp : pp y-pp (N^2) ≤ D*N := by
    have h := abs_psi_sub_theta_le_mul_sqrt y
    have hy' : √y = N+N^(1/5:ℝ) := Real.sqrt_sq (by positivity)
    rw [hy'] at h
    unfold pp D
    linarith only [mul_le_mul_of_nonneg_left f (show 0 ≤ (log 4+4)*3 by positivity),(abs_le.mp h).2,Chebyshev.theta_le_psi (N^2)]
  have hp' : 2*((log N)^k * (pp y-pp (N^2))) ≤ N*N^costExp := by
    have hle := Real.rpow_le_rpow_of_exponent_le hn.le (show Locality.e ≤ costExp by unfold costExp; linarith)
    linarith only [mul_le_mul_of_nonneg_left hp (pow_nonneg lp.le k),
      mul_le_mul_of_nonneg_left (hw.trans hle) np.le]
  rw [charge_diff,show shift (N^2) (N^2) = 0 by rw [shift,sub_self]]
  dsimp only [y] at hE hp'
  linarith only [hE,hp']


#print axioms offset
#print axioms local_charge
end

section
open LocalLegendre.Spectral LocalLegendre.SplitLine
open LocalLegendre.Locality (pos_e small_e)


def badExp : ℝ := costExp+Locality.e/2

theorem short_span {N : ℕ} (hn : 1 ≤ (N:ℝ)) : span N ≤ N := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(1/5:ℝ))).trans
  exact (Real.rpow_le_rpow_of_exponent_le hn (show (1/5:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)

theorem restricted (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Thin N → chargeAt N Locality.e k (Spectral.edge N (span N)) - chargeAt N Locality.e k ((N:ℝ)^2) ≤ (N:ℝ)*(N:ℝ)^costExp := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (local_charge k),
    eventually_gt_atTop (1:ℕ)] with N total hn thin
  specialize total thin
  have h1 : 1 < (N:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans h1
  have upper : Spectral.edge N (span N) ≤ ((N:ℝ)+(N:ℝ)^(1/5:ℝ))^2 := by
    unfold Spectral.edge
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add (le_refl _) (Nat.floor_le (by positivity))
  have ub := charge_mono h1 (by unfold Spectral.edge; positivity) upper Locality.e k
  exact (sub_le_sub ub (le_refl _)).trans total

theorem rare (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Thin N → (((range (span N)) ∩ expensive N Locality.e k).card:ℝ) ≤ (N:ℝ)^badExp := by
  filter_upwards [restricted k,eventually_gt_atTop (1:ℕ)] with N total hn thin
  specialize total thin
  have h1 : 1 < (N:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans h1
  let W (i : ℕ) := chargeAt N Locality.e k (Spectral.edge N i)
  have hw : Monotone W := by
    intro i j hij
    exact charge_mono h1 (by unfold Spectral.edge; positivity) (edge_mono N hij) _ _
  have sum : ∑ _i ∈ range (span N) ∩ expensive N Locality.e k, floorLength N Locality.e ≤
      ∑ i ∈ range (span N),(W (i+1)-W i) := by
    have sub : range (span N) ∩ expensive N Locality.e k ⊆ range (span N) := inter_subset_left
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
      (fun i _ _ => sub_nonneg.mpr (hw (Nat.le_succ _))))
    exact sum_le_sum fun i hi => (mem_filter.mp (mem_inter.mp hi).2).2.le
  rw [sum_const,nsmul_eq_mul,sum_range_sub] at sum
  unfold W at sum
  rw [show Spectral.edge N 0 = (N:ℝ)^2 by simp [Spectral.edge]] at sum
  have fp : 0<floorLength N Locality.e := by unfold floorLength; positivity
  apply le_of_mul_le_mul_right _ fp
  apply (sum.trans total).trans_eq
  have eq : (N:ℝ)^badExp=(N:ℝ)^costExp*(N:ℝ)^(Locality.e/2) := by rw [←Real.rpow_add np,badExp]
  rw [eq,floorLength]
  field_simp

theorem abundant_block :
    ∀ᶠ N : ℕ in atTop, Thin N → (((range (span N)).filter fun i => ¬abundant N i Locality.e).card:ℝ) ≤
      (N:ℝ)^badExp := by
  filter_upwards [rare 1,good_abundant pos_e small_e,eventually_gt_atTop (1:ℕ)] with N h g hn thin
  specialize h thin
  have a : 1 < (N:ℝ) := by exact_mod_cast hn
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨m,b⟩ := mem_filter.mp hi
  exact mem_inter.mpr ⟨m,of_not_not (fun ok => b (g i
    ((mem_range.mp m).trans_le (short_span a.le)) ok))⟩

theorem empty_block :
    ∀ᶠ N : ℕ in atTop, Thin N → (((range (span N)).filter fun i => emptyRow (N+i)).card:ℝ) ≤
      (N:ℝ)^badExp := by
  have he := pos_e
  filter_upwards [abundant_block,
    eventually_gt_atTop (1:ℕ)] with N h hn thin
  specialize h thin
  have nr : 1<(N:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans nr
  have lp := Real.log_pos nr
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨m,b⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨m,?_⟩
  intro good
  have u : floorLength N Locality.e ≤ N :=
    div_le_self np.le (Real.one_le_rpow nr.le (by positivity))
  have len : (N:ℝ)≤Spectral.edge N (i+1)-Spectral.edge N i := by
    unfold Spectral.edge
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  obtain ⟨S,s,c⟩ := good _ _ le_rfl le_rfl (u.trans len)
  have ps : 0<(S.card:ℝ) := lt_of_lt_of_le (div_pos (np.trans_le len) (by positivity)) s
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<S.card by exact_mod_cast ps)
  obtain ⟨a,l,r⟩ := c p hp
  apply b
  unfold Spectral.edge at l r
  refine ⟨p,a,by exact_mod_cast l,?_⟩
  rw [Nat.cast_add,Nat.cast_one,←add_assoc] at r
  exact_mod_cast r


#print axioms rare
#print axioms abundant_block
#print axioms empty_block
#print axioms short_span
#print axioms restricted
end

end LocalLegendre.RunFifth
