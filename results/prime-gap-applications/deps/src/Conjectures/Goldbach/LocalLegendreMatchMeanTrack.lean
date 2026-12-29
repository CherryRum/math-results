import Conjectures.Goldbach.LocalLegendreMatchMeanUniform

/-! Uniform use of the prime number theorem, including both cofactor endpoints. -/

noncomputable section
namespace LocalLegendre.MatchMean
open Finset Real Filter
open scoped Classical Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {i j k l n m r p q d N M a h A B : ℕ} {x y c t u z L : ℝ}
variable {S P Q : Finset ℕ} {f g : ℕ → ℝ} {b : Bool}
variable {H K D A₀ B₀ : ℕ} {α β ε C δ : ℝ}

open AnalyticNumberTheory.SieveMethods hiding e
open AnalyticNumberTheory.PrimeDistribution
variable {U V I J : Finset ℕ} {e : ℕ} {s t₀ y₀ ξ : ℝ}

theorem typical (cp : 0<c) (ep : 0<δ) (eu : δ≤1/10) :
    ∀ᶠ x : ℝ in atTop,regular x c δ := by
  have out := tendsto_primePi_mul_log_div_atTop
  have u := out.eventually (gt_mem_nhds (by linarith : (1:ℝ)<1+δ/4))
  have l := out.eventually (lt_mem_nhds (by linarith : (1:ℝ)-δ/4<1))
  obtain ⟨R,r⟩ := eventually_atTop.1 (l.and u)
  filter_upwards [eventually_ge_atTop (3:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop (2/c),cut_exceeds cp 2,cut_exceeds cp R,
    log_margin cp (by positivity : 0<δ/4)] with x hx hl hc h2 hR margin
  rw [div_le_iff₀ cp,mul_comm] at hc
  have xp : 0<x := by linarith
  have lp : 0<log x := by linarith
  refine ⟨hx,hl,hc,h2,?_⟩
  intro y h k
  have yp : 0<y := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (h2.trans h)
  have low : (1-δ/4)*log x ≤ log y := by
    apply le_trans _ (Real.log_le_log (by unfold cut;positivity) h)
    rw [cut,Real.log_div xp.ne' (by positivity)]
    have b := Real.log_le_log (by positivity : 0<c*log x)
      (by linarith only [hc] : c*log x ≤4*(c*log x))
    linarith
  have high : log y≤(1+δ/4)*log x := by
    apply (Real.log_le_log yp k).trans
    rw [mul_comm 4 x,mul_assoc,Real.log_mul xp.ne' (by positivity)]
    linarith
  obtain ⟨a,b⟩ := r y (hR.trans h)
  change 1-δ/4<primePi y*log y/y at a
  change primePi y*log y/y<1+δ/4 at b
  have pi0 : 0≤primePi y := by unfold primePi;positivity
  have t := mul_pos ep lp
  refine ⟨⟨by linarith only [t,low],by linarith only [t,high]⟩,
    convert_bounds ep eu yp.le ((lt_div_iff₀ yp).mp a).le ((div_lt_iff₀ yp).mp b).le ?_ ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left low pi0]
  linarith only [mul_le_mul_of_nonneg_left high pi0]

theorem location (h : regular x c δ) : cut x c ≤ x/2 ∧ 2*x≤4*x*(c*log x) := by
  have xp : 0<x := by linarith only [h.1]
  have g := h.2.2.1
  exact ⟨div_le_div_of_nonneg_left xp.le (by norm_num) g,by nlinarith only [xp,g]⟩

theorem local_pnt (h : regular x c δ) (e : x/2≤y) (r : y≤x*(c*log x)) :
    PNT x δ y ∧ PNT x δ (4*y) := by
  have xp : 0<x := by linarith only [h.1]
  have w : 4*y≤4*x*(c*log x) := by linarith only [r]
  have z := (location h).1.trans e
  exact ⟨(h.2.2.2.2 y z (by linarith)).2,
    (h.2.2.2.2 _ (z.trans (by linarith)) w).2⟩

#print axioms typical
#print axioms location
#print axioms local_pnt
end LocalLegendre.MatchMean
